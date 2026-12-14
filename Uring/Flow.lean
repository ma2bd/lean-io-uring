/-
  Uring/Flow.lean

  Eio-inspired capability handles (`File`, `Socket`, `Listener`) and high-level
  streaming abstractions (`Flow.Source`, `Flow.Sink`, pipelined zero-copy `Flow.copy`)
  that completely hide SQ/CQ indices, SQEs, CQEs, and buffer lifetimes behind typed APIs.
-/
import Uring.Runtime

namespace Uring

/-! ### Capability-Typed Resource Handles (No Raw FDs Exposed) -/

/-- Capability handle to an open file managed by a `Switch`. -/
structure File where
  private mk ::
  private fd     : Int32
  private closed : IO.Ref Bool
  private sw     : Switch

namespace File

private def attach (sw : Switch) (fd : Int32) : UringM File := do
  let closedRef ← IO.mkRef false
  let f : File := ⟨fd, closedRef, sw⟩
  sw.onRelease (do
    let already ← closedRef.modifyGet fun c => (c, true)
    if !already then
      let _ ← UringM.submitOp (.close fd)
      pure ())
  return f

/-- Open a file asynchronously via `IORING_OP_OPENAT` (zero POSIX `open()` syscall!) and attach to `sw`. -/
def openAsync (sw : Switch) (path : String) (portableFlags : UInt32) (mode : UInt32 := 0o644) :
    UringM File :=
  UringM.withSlot fun pathSlot => do
    let r ← UringM.getReactor
    let pathBytes := path.toUTF8.push 0 -- NUL-terminated C string in pinned slot
    r.writeSlotBytes pathSlot pathBytes 0
    let pathAddr ← r.slotAddr pathSlot
    let nativeFlags ← Posix.nativeOpenFlags portableFlags
    let fd ← sw.submitChecked (.openat atFdcwd pathAddr nativeFlags mode) (some pathSlot)
    attach sw fd

/-- Open a file for reading asynchronously via `IORING_OP_OPENAT` and attach to `sw`. -/
def openReadAsync (sw : Switch) (path : String) (direct : Bool := false) : UringM File := do
  let flags := if direct then Posix.OpenFlags.rdonly ||| Posix.OpenFlags.direct else Posix.OpenFlags.rdonly
  openAsync sw path flags

/-- Open (creating/truncating) a file for writing asynchronously via `IORING_OP_OPENAT` and attach to `sw`. -/
def openWriteAsync (sw : Switch) (path : String) (direct : Bool := false) : UringM File := do
  let base := Posix.OpenFlags.wronly ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc
  let flags := if direct then base ||| Posix.OpenFlags.direct else base
  openAsync sw path flags

/-- Open a file for reading and attach its lifecycle to `sw`. -/
def openRead (sw : Switch) (path : String) (direct : Bool := false) : UringM File := do
  let flags := if direct then Posix.OpenFlags.rdonly ||| Posix.OpenFlags.direct else Posix.OpenFlags.rdonly
  let fd ← Posix.openFile path flags
  attach sw fd

/-- Open (creating/truncating) a file for writing and attach its lifecycle to `sw`. -/
def openWrite (sw : Switch) (path : String) (direct : Bool := false) : UringM File := do
  let base := Posix.OpenFlags.wronly ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc
  let flags := if direct then base ||| Posix.OpenFlags.direct else base
  let fd ← Posix.openFile path flags
  attach sw fd

/-- Open (creating/truncating) a file for reading and writing and attach to `sw`. -/
def openReadWrite (sw : Switch) (path : String) : UringM File := do
  let flags := Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc
  let fd ← Posix.openFile path flags
  attach sw fd

private def checkOpen (f : File) : UringM Unit := do
  if ← f.closed.get then
    throw (IO.userError "File handle is closed")

private def decodeStatxSizeLE (bs : ByteArray) : UInt64 :=
  let b (i : Nat) : UInt64 := (bs.get! (40 + i)).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
  (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Query the file's current byte length asynchronously via `IORING_OP_STATX` (`AT_EMPTY_PATH`,
    zero blocking POSIX `fstat` syscalls on the reactor thread). -/
def size (f : File) : UringM UInt64 := do
  f.checkOpen
  UringM.withTwoSlots fun emptyPathSlot statSlot => do
    let r ← UringM.getReactor
    r.writeSlotBytes emptyPathSlot (ByteArray.mk #[0])
    let pathAddr ← r.slotAddr emptyPathSlot
    let statAddr ← r.slotAddr statSlot
    let _ ← f.sw.submitChecked
      (.statx f.fd pathAddr statAddr statxSizeMask atEmptyPath) (some statSlot) [emptyPathSlot]
    let statBytes ← r.readSlotBytes statSlot 256
    return decodeStatxSizeLE statBytes

/-- Resize the file via `ftruncate` (useful for pre-allocating destination files in `urcp`). -/
def truncate (f : File) (sz : UInt64) : UringM Unit := do
  f.checkOpen
  Posix.ftruncate f.fd sz

/-- Explicitly close the file asynchronously via `IORING_OP_CLOSE` (idempotent). -/
def close (f : File) : UringM Unit := do
  let already ← f.closed.modifyGet fun c => (c, true)
  if !already then
    let _ ← f.sw.submitChecked (.close f.fd)
    pure ()

/-- Asynchronously flush file data and metadata to disk via `IORING_OP_FSYNC`. -/
def fsync (f : File) (flags : UInt32 := 0) : UringM Unit := do
  f.checkOpen
  let _ ← f.sw.submitChecked (.fsync f.fd flags)
  pure ()

/-- Asynchronously flush file data (without unnecessary metadata updates) via `IORING_OP_FSYNC`
    with `FsyncFlags.datasync` (`IORING_FSYNC_DATASYNC`). -/
def fdatasync (f : File) : UringM Unit :=
  f.fsync FsyncFlags.datasync

/-- Zero-copy fixed-buffer positional read (`IORING_OP_READ_FIXED`) into a registered `SlotId`. -/
def readFixedAt (f : File) (slot : SlotId) (len : UInt32) (offset : UInt64) : UringM Nat := do
  f.checkOpen
  let r ← UringM.getReactor
  let addr ← r.slotAddr slot
  let res ← f.sw.submitChecked (.readFixed f.fd slot.toBufferIndex addr len offset) (some slot)
  return res.toNatClampNeg

/-- Zero-copy fixed-buffer positional write (`IORING_OP_WRITE_FIXED`) from a registered `SlotId`. -/
def writeFixedAt (f : File) (slot : SlotId) (len : UInt32) (offset : UInt64) : UringM Nat := do
  f.checkOpen
  let r ← UringM.getReactor
  let addr ← r.slotAddr slot
  let res ← f.sw.submitChecked (.writeFixed f.fd slot.toBufferIndex addr len offset) (some slot)
  return res.toNatClampNeg

/-- Write the complete `[0, len)` slice of a registered `SlotId` at `offset`, handling short writes. -/
def writeFixedAllAt (f : File) (slot : SlotId) (len : UInt32) (offset : UInt64) : UringM Unit := do
  f.checkOpen
  let r ← UringM.getReactor
  let baseAddr ← r.slotAddr slot
  let mut written : UInt32 := 0
  while written < len do
    let rem := len - written
    let addr := baseAddr + written.toUInt64
    let res ← f.sw.submitChecked (.writeFixed f.fd slot.toBufferIndex addr rem (offset + written.toUInt64)) (some slot)
    let n := res.toNatClampNeg.toUInt32
    if n == 0 then
      throw (IO.userError "File.writeFixedAllAt: unexpected 0-byte write")
    written := written + n

/-- High-level positional read returning up to `len` bytes as an exclusive Lean `ByteArray`
    (chunks automatically across multiple reads when `len` exceeds the reactor's slot size,
    stopping early on EOF). -/
def readAt (f : File) (len : UInt32) (offset : UInt64) : UringM ByteArray :=
  UringM.withSlot fun slot => do
    f.checkOpen
    let r ← UringM.getReactor
    let cap := (← r.slotSize).toNat
    let target := len.toNat
    let mut out := ByteArray.emptyWithCapacity target
    let mut done : Nat := 0
    while done < target do
      let req := min cap (target - done)
      let n ← f.readFixedAt slot (UInt32.ofNat req) (offset + UInt64.ofNat done)
      if n == 0 then
        break
      let chunk ← r.readSlotBytes slot (UInt32.ofNat n)
      out := out ++ chunk
      done := done + n
    return out

/-- High-level positional write from a Lean `ByteArray` (handles chunking if larger than slot size). -/
def writeAt (f : File) (data : ByteArray) (offset : UInt64) : UringM Unit :=
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    let cap := (← r.slotSize).toNat
    let mut done : Nat := 0
    while done < data.size do
      let chunkLen := min cap (data.size - done)
      let chunk := data.extract done (done + chunkLen)
      r.writeSlotBytes slot chunk
      f.writeFixedAllAt slot (UInt32.ofNat chunkLen) (offset + UInt64.ofNat done)
      done := done + chunkLen

end File

/-- Capability handle to an active connected TCP socket managed by a `Switch`. -/
structure Socket where
  private mk ::
  private fd     : Int32
  private closed : IO.Ref Bool
  private sw     : Switch

namespace Socket

def attach (sw : Switch) (fd : Int32) : UringM Socket := do
  let closedRef ← IO.mkRef false
  let sock : Socket := ⟨fd, closedRef, sw⟩
  sw.onRelease (do
    let already ← closedRef.modifyGet fun c => (c, true)
    if !already then
      let _ ← UringM.submitOp (.close fd)
      pure ())
  return sock

/--
  Connect a TCP client socket asynchronously via `IORING_OP_CONNECT` (zero blocking `connect()`
  syscalls!) to an IPv4 (`"127.0.0.1"`) or IPv6 (`"::1"`) numeric host and port, attached to `sw`.
-/
def connect (sw : Switch) (host : String) (port : UInt16) : UringM Socket := do
  let saBytes ← Posix.encodeSockaddr host port
  let isIpv6 := saBytes.size > 16
  let fd ← Posix.tcpSocket isIpv6
  let sock ← attach sw fd
  UringM.withSlot fun addrSlot => do
    let r ← UringM.getReactor
    r.writeSlotBytes addrSlot saBytes 0
    let addrPtr ← r.slotAddr addrSlot
    let _ ← sw.submitChecked (.connect fd addrPtr saBytes.size.toUInt32) (some addrSlot)
    pure ()
  return sock

/-- Connect a TCP client socket asynchronously to `127.0.0.1:port` via `IORING_OP_CONNECT` and attach to `sw`. -/
def connectLoopback (sw : Switch) (port : UInt16) : UringM Socket :=
  connect sw "127.0.0.1" port

private def checkOpen (s : Socket) : UringM Unit := do
  if ← s.closed.get then
    throw (IO.userError "Socket handle is closed")

/-- Explicitly close the socket asynchronously via `IORING_OP_CLOSE` (idempotent). -/
def close (s : Socket) : UringM Unit := do
  let already ← s.closed.modifyGet fun c => (c, true)
  if !already then
    let _ ← s.sw.submitChecked (.close s.fd)
    pure ()

/-- Asynchronously half-close or shut down the socket via `IORING_OP_SHUTDOWN`
    (defaults to `ShutdownHow.wr` to send a TCP `FIN` while keeping the read side open). -/
def shutdown (s : Socket) (how : UInt32 := ShutdownHow.wr) : UringM Unit := do
  s.checkOpen
  let _ ← s.sw.submitChecked (.shutdown s.fd how)
  pure ()

/-- Enable or disable `TCP_NODELAY` (Nagle's algorithm) on this socket. -/
def setTcpNoDelay (s : Socket) (enable : Bool := true) : UringM Unit := do
  s.checkOpen
  Posix.setTcpNoDelay s.fd enable

/-- Zero-copy `IORING_OP_RECV` into a pinned `SlotId` (returns `0` on peer EOF). -/
def recvSlot (s : Socket) (slot : SlotId) (maxLen : UInt32) : UringM Nat := do
  s.checkOpen
  let r ← UringM.getReactor
  let addr ← r.slotAddr slot
  let res ← s.sw.submitChecked (.recv s.fd addr maxLen) (some slot)
  return res.toNatClampNeg

/-- Zero-copy `IORING_OP_SEND` (`MSG_NOSIGNAL`) of `[offset, offset + len)` from a pinned `SlotId`, handling short writes. -/
def sendSlotRangeAll (s : Socket) (slot : SlotId) (offset len : UInt32) : UringM Unit := do
  s.checkOpen
  let r ← UringM.getReactor
  let baseAddr ← r.slotAddr slot
  let mut sent : UInt32 := 0
  while sent < len do
    let rem := len - sent
    let res ← s.sw.submitChecked
      (.send s.fd (baseAddr + offset.toUInt64 + sent.toUInt64) rem MsgFlags.nosignal) (some slot)
    let n := res.toNatClampNeg.toUInt32
    if n == 0 then
      throw (IO.userError "Socket.sendSlotRangeAll: peer closed connection mid-write")
    sent := sent + n

/-- Zero-copy `IORING_OP_SEND` of `[0, len)` from a pinned `SlotId`, handling short writes. -/
def sendSlotAll (s : Socket) (slot : SlotId) (len : UInt32) : UringM Unit :=
  s.sendSlotRangeAll slot 0 len

/--
  Kernel zero-copy `IORING_OP_SEND_ZC` (`MSG_NOSIGNAL`) of `[offset, offset + len)` from a pinned `SlotId`.
  The pinned slot remains kernel-owned until the kernel delivers the `IORING_CQE_F_NOTIF`
  notification CQE confirming DMA completion.
-/
def sendZeroCopySlotRangeAll (s : Socket) (slot : SlotId) (offset len : UInt32) : UringM Unit := do
  s.checkOpen
  let r ← UringM.getReactor
  let baseAddr ← r.slotAddr slot
  let mut sent : UInt32 := 0
  while sent < len do
    let rem := len - sent
    let res ← s.sw.submitChecked
      (.sendZc s.fd (baseAddr + offset.toUInt64 + sent.toUInt64) rem MsgFlags.nosignal) (some slot)
    let n := res.toNatClampNeg.toUInt32
    if n == 0 then
      throw (IO.userError "Socket.sendZeroCopySlotRangeAll: peer closed connection mid-write")
    sent := sent + n

/-- Kernel zero-copy `IORING_OP_SEND_ZC` of `[0, len)` from a pinned `SlotId`. -/
def sendZeroCopySlotAll (s : Socket) (slot : SlotId) (len : UInt32) : UringM Unit :=
  s.sendZeroCopySlotRangeAll slot 0 len

/-- High-level `recv` returning a `ByteArray` (empty `ByteArray` on EOF). -/
def recv (s : Socket) (maxLen : UInt32 := 4096) : UringM ByteArray :=
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    let cap ← r.slotSize
    let n ← s.recvSlot slot (min maxLen cap)
    if n == 0 then return ByteArray.empty
    r.readSlotBytes slot (UInt32.ofNat n)

/-- High-level `sendAll` transmitting an entire `ByteArray`. -/
def sendAll (s : Socket) (data : ByteArray) : UringM Unit :=
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    let cap := (← r.slotSize).toNat
    let mut done : Nat := 0
    while done < data.size do
      let chunkLen := min cap (data.size - done)
      r.writeSlotBytes slot (data.extract done (done + chunkLen))
      s.sendSlotAll slot (UInt32.ofNat chunkLen)
      done := done + chunkLen

end Socket

/-- Capability handle to a listening TCP socket managed by a `Switch`. -/
structure Listener where
  private mk ::
  private fd     : Int32
  /-- Bound local TCP port number. -/
  port           : UInt16
  private closed : IO.Ref Bool
  private sw     : Switch

namespace Listener

/-- Bind a listening TCP socket on any numeric IPv4 (`"127.0.0.1"`, `"0.0.0.0"`) or IPv6
    (`"::1"`, `"::"`) address (`port = 0` chooses an ephemeral port). -/
def bind (sw : Switch) (host : String := "127.0.0.1") (port : UInt16 := 0) (backlog : UInt32 := 128) :
    UringM Listener := do
  let (fd, boundPort) ← Posix.tcpListenAddr host port backlog
  let closedRef ← IO.mkRef false
  let l : Listener := ⟨fd, boundPort, closedRef, sw⟩
  sw.onRelease (do
    let already ← closedRef.modifyGet fun c => (c, true)
    if !already then
      let _ ← UringM.submitOp (.close fd)
      pure ())
  return l

/-- Bind a listening TCP socket on `127.0.0.1:port` (`port = 0` chooses an ephemeral port). -/
def bindLoopback (sw : Switch) (port : UInt16 := 0) (backlog : UInt32 := 128) : UringM Listener :=
  bind sw "127.0.0.1" port backlog

private def checkOpen (l : Listener) : UringM Unit := do
  if ← l.closed.get then
    throw (IO.userError "Listener handle is closed")

/-- Accept a new client connection via `IORING_OP_ACCEPT` and attach it to `clientSw`. -/
def accept (l : Listener) (clientSw : Switch) : UringM Socket := do
  l.checkOpen
  let clientFd ← l.sw.submitChecked (.accept l.fd)
  Socket.attach clientSw clientFd

/--
  Arm a single multishot `IORING_OP_ACCEPT` (`IORING_ACCEPT_MULTISHOT`) that invokes
  `onConn` for every incoming connection (forked onto `clientSw`) until `maxConns`
  connections have been accepted (or indefinitely if `maxConns == 0`).
  Tracked on `l.sw` so sibling errors cancel and drain the multishot accept cleanly.
-/
def acceptMultishot (l : Listener) (clientSw : Switch) (maxConns : Nat := 0)
    (onConn : Socket → UringM Unit) : UringM Unit := do
  l.checkOpen
  ⟨fun r k => do
    let countRef ← IO.mkRef (0 : Nat)
    let tokRef : IO.Ref (Option UInt64) ← IO.mkRef none
    let finishedRef ← IO.mkRef false
    let completeOnce (res : Except IO.Error Unit) : IO Unit := do
      let first ← finishedRef.modifyGet fun d => (!d, true)
      if first then k res
    let onEvent : RawCqe → IO Unit := fun cqe => do
      if cqe.isOk then
        let clientFd := cqe.res
        let n ← countRef.modifyGet fun c => (c + 1, c + 1)
        let spawnAct : UringM Unit := do
          let sock ← Socket.attach clientSw clientFd
          clientSw.fork (onConn sock)
        spawnAct.runCont r fun
          | .ok ()   => pure ()
          | .error e => do
            clientSw.recordError e
            l.sw.recordError e
        if maxConns > 0 && n ≥ maxConns && cqe.hasMore then
          if let some tok ← tokRef.get then
            r.cancelToken tok
        if !cqe.hasMore then
          completeOnce (.ok ())
      else
        if !cqe.hasMore then
          let swCancelling ← l.sw.isCancelling
          if cqe.errno? == some Errno.ecanceled && (maxConns > 0 || swCancelling) then
            completeOnce (.ok ())
          else
            completeOnce (.error (IO.userError s!"acceptMultishot failed with res={cqe.res}"))
    l.sw.submitMultishotCont (.accept l.fd 0 AcceptFlags.multishot.toUInt16) onEvent fun
      | .ok tok  => tokRef.set (some tok)
      | .error e => completeOnce (.error e)⟩

/-- Explicitly close the listener asynchronously via `IORING_OP_CLOSE` (idempotent). -/
def close (l : Listener) : UringM Unit := do
  let already ← l.closed.modifyGet fun c => (c, true)
  if !already then
    let _ ← l.sw.submitChecked (.close l.fd)
    pure ()

end Listener

/-- Provided Buffer Ring (`IORING_REGISTER_PBUF_RING`) attached to a `Switch`. -/
structure BufferRing where
  private mk ::
  /-- Backing C `RawBufferRing` mmap and descriptor table. -/
  private raw : RawBufferRing
  /-- Buffer group identifier passed to `IOSQE_BUFFER_SELECT`. -/
  bgid        : UInt16
  /-- Byte capacity of each buffer entry in the ring. -/
  bufferSize  : UInt32
  private sw  : Switch

namespace BufferRing

/-- Create and register a power-of-two provided buffer ring on the current reactor,
    automatically unregistering and unmapping it when `sw` closes. -/
def create (sw : Switch) (entries : UInt32) (bufferSize : UInt32) (bgid : UInt16 := 0) :
    UringM BufferRing := do
  let r ← UringM.getReactor
  let raw ← r.createRawBufferRing entries bufferSize bgid
  let br : BufferRing := ⟨raw, bgid, bufferSize, sw⟩
  sw.onRelease (do r.destroyRawBufferRing raw)
  return br

/-- Zero-preallocation `IORING_OP_RECV` using `IOSQE_BUFFER_SELECT`: kernel selects a
    buffer `bid` from `br` only when data arrives. Returns empty `ByteArray` on peer EOF,
    otherwise copies out and immediately recycles `bid` back to the kernel. -/
def recvFrom (br : BufferRing) (sock : Socket) : UringM ByteArray := do
  sock.checkOpen
  let cqe ← br.sw.submitOp (.recvBufferRing sock.fd br.bgid 0 0) none
  if !cqe.isOk then
    throw (IO.userError s!"BufferRing.recvFrom failed with res={cqe.res}")
  let n := cqe.res.toNatClampNeg
  if n == 0 then
    if let some bid := cqe.bufferId? then
      RawBufferRing.recycle br.raw bid
    return ByteArray.empty
  match cqe.bufferId? with
  | none => throw (IO.userError "BufferRing.recvFrom: CQE missing IORING_CQE_F_BUFFER")
  | some bid =>
    let bs ← RawBufferRing.readBytes br.raw bid (UInt32.ofNat n)
    RawBufferRing.recycle br.raw bid
    return bs

private structure MultishotStreamState where
  queue     : Array (UringM Unit) := #[]
  running   : Bool := false
  armed     : Bool := false
  paused    : Bool := false
  eof       : Bool := false
  streamErr : Option IO.Error := none
  tok       : Option UInt64 := none

private def runMultishotStream (br : BufferRing) (sock : Socket) (maxQueued : Nat)
    (handleCqe : RawCqe → IO (Except IO.Error (Option (UringM Unit)))) : UringM Unit := do
  sock.checkOpen
  let highWater : Nat := max 1 maxQueued
  let lowWater  : Nat := highWater / 2
  ⟨fun r k => do
    let stateRef : IO.Ref MultishotStreamState ← IO.mkRef {}
    let finishedRef ← IO.mkRef false
    let completeOnce (res : Except IO.Error Unit) : IO Unit := do
      let first ← finishedRef.modifyGet fun d => (!d, true)
      if first then k res
    let pumpRef : IO.Ref (IO Unit) ← IO.mkRef (pure ())
    let armRef  : IO.Ref (IO Unit) ← IO.mkRef (pure ())

    let onEvent : RawCqe → IO Unit := fun cqe => do
      let extracted ← handleCqe cqe
      let swCancelling ← br.sw.isCancelling
      let cancelTok? ← stateRef.modifyGet fun s =>
        let stillArmed := cqe.hasMore
        let tokNow := if stillArmed then s.tok else none
        let isBackpressureCancel :=
          !cqe.isOk && cqe.errno? == some Errno.ecanceled &&
          s.paused && s.streamErr.isNone && !swCancelling
        let isEnobufsPause :=
          !cqe.isOk && cqe.errno? == some Errno.enobufs &&
          s.streamErr.isNone && !swCancelling
        let hitEof :=
          s.eof ||
          (cqe.isOk && cqe.res == 0) ||
          (!cqe.isOk && !isBackpressureCancel && !isEnobufsPause) ||
          (!stillArmed && !s.paused && !isBackpressureCancel && !isEnobufsPause)
        let paused0 := if isEnobufsPause then true else s.paused
        match extracted with
        | .error e =>
          let err' := s.streamErr.orElse fun _ => some e
          let tokToCancel := if stillArmed then tokNow else none
          (tokToCancel, { s with armed := stillArmed, tok := tokNow, eof := true,
                                 paused := false, streamErr := err', queue := #[] })
        | .ok none =>
          (none, { s with armed := stillArmed, tok := tokNow, eof := hitEof, paused := paused0 })
        | .ok (some act) =>
          if s.streamErr.isSome then
            (none, { s with armed := stillArmed, tok := tokNow, eof := hitEof })
          else
            let q' := s.queue.push act
            -- Apply bounded TCP backpressure: cancel multishot recv on THIS socket once
            -- queued chunks hit `highWater`, letting the kernel TCP window throttle the peer
            -- without starving sibling sockets sharing `br`.
            if q'.size ≥ highWater && stillArmed && !paused0 && !hitEof then
              (tokNow, { s with armed := stillArmed, tok := tokNow, eof := hitEof,
                                paused := true, queue := q' })
            else
              (none, { s with armed := stillArmed, tok := tokNow, eof := hitEof,
                              paused := paused0, queue := q' })
      if let some tok := cancelTok? then
        r.cancelToken tok
      (← pumpRef.get)

    let arm : IO Unit := do
      let shouldArm ← stateRef.modifyGet fun s =>
        if s.armed || s.eof || s.streamErr.isSome then
          (false, s)
        else
          (true, { s with armed := true, paused := false, tok := none })
      if !shouldArm then return
      br.sw.submitMultishotCont (.recvMultishot sock.fd br.bgid 0) onEvent fun
        | .error e => do
          stateRef.modify fun s =>
            let err' := s.streamErr.orElse fun _ => some e
            { s with armed := false, tok := none, eof := true, paused := false, streamErr := err' }
          (← pumpRef.get)
        | .ok tok => do
          let needCancel ← stateRef.modifyGet fun s =>
            if !s.armed then
              (true, s)
            else
              ((s.streamErr.isSome || s.paused), { s with tok := some tok })
          if needCancel then
            r.cancelToken tok

    let pump : IO Unit := do
      let swCancelling ← br.sw.isCancelling
      let (step, shouldRearm) ← stateRef.modifyGet fun s =>
        if s.running then
          ((Sum.inl none, false), s)
        else
          match s.streamErr with
          | some e =>
            if !s.armed then
              ((Sum.inl (some (.error e)), false), { s with queue := #[] })
            else
              ((Sum.inl none, false), { s with queue := #[] })
          | none =>
            match s.queue[0]? with
            | some act =>
              let rest := s.queue.extract 1 s.queue.size
              let rearm := s.paused && !s.armed && !s.eof && !swCancelling && rest.size ≤ lowWater
              ((Sum.inr act, rearm), { s with queue := rest, running := true })
            | none =>
              if s.paused && !s.armed && !s.eof then
                if swCancelling then
                  ((Sum.inl (some (.ok ())), false), { s with paused := false, eof := true })
                else
                  ((Sum.inl none, true), s)
              else if !s.armed && s.eof then
                ((Sum.inl (some (.ok ())), false), s)
              else
                ((Sum.inl none, false), s)
      if shouldRearm then
        (← armRef.get)
      match step with
      | .inl none => pure ()
      | .inl (some res) => completeOnce res
      | .inr act =>
        act.runCont r fun res => do
          let cancelTok? ← stateRef.modifyGet fun s =>
            match res with
            | .ok () => (none, { s with running := false })
            | .error e =>
              let err' := s.streamErr.orElse fun _ => some e
              let tokToCancel := if s.armed then s.tok else none
              (tokToCancel, { s with running := false, queue := #[], paused := false, streamErr := err' })
          if let some tok := cancelTok? then
            r.cancelToken tok
          let nextPump ← pumpRef.get
          r.enqueueReady nextPump

    armRef.set arm
    pumpRef.set pump
    arm⟩

/--
  Arm a single multishot `IORING_OP_RECV` (`IORING_RECV_MULTISHOT` + `IOSQE_BUFFER_SELECT`)
  streaming incoming chunks from `sock` via provided buffer ring `br` with zero per-request
  SQE submission. Recycles each kernel-selected buffer ID immediately and executes `onChunk`
  strictly sequentially in FIFO order, applying bounded TCP backpressure once `maxQueued`
  chunks are buffered (pausing and automatically re-arming once the consumer catches up).
  Callback errors cancel only this socket's multishot recv without aborting `br.sw`.
-/
def recvMultishot (br : BufferRing) (sock : Socket) (onChunk : ByteArray → UringM Unit)
    (maxQueued : Nat := 64) : UringM Unit :=
  runMultishotStream br sock maxQueued fun cqe => do
    if cqe.isOk then
      let n := cqe.res.toNatClampNeg
      if n == 0 then
        if let some bid := cqe.bufferId? then
          RawBufferRing.recycle br.raw bid
        return .ok none
      else
        match cqe.bufferId? with
        | some bid =>
          let bs ← RawBufferRing.readBytes br.raw bid (UInt32.ofNat n)
          RawBufferRing.recycle br.raw bid
          return .ok (some (onChunk bs))
        | none =>
          return .error (IO.userError "BufferRing.recvMultishot: missing IORING_CQE_F_BUFFER")
    else
      if let some bid := cqe.bufferId? then
        RawBufferRing.recycle br.raw bid
      return .ok none

/--
  Zero-copy multishot `IORING_OP_RECV` variant: recycles each kernel-selected buffer ID
  immediately and executes `onBytes n` strictly sequentially in FIFO order with bounded
  `maxQueued` backpressure. Drains in-flight callbacks before returning and isolates callback
  errors to this connection rather than aborting `br.sw`.
-/
def recvMultishotCount (br : BufferRing) (sock : Socket) (onBytes : Nat → UringM Unit)
    (maxQueued : Nat := 64) : UringM Unit :=
  runMultishotStream br sock maxQueued fun cqe => do
    if let some bid := cqe.bufferId? then
      RawBufferRing.recycle br.raw bid
    if cqe.isOk then
      let n := cqe.res.toNatClampNeg
      if n > 0 then
        return .ok (some (onBytes n))
      else
        return .ok none
    else
      return .ok none

end BufferRing

/-! ### Post-POSIX Asynchronous Filesystem Operations (`FS`) -/

namespace FS

private def decodeUInt64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  let b (i : Nat) : UInt64 := (bs.get! (off + i)).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
  (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

private def submitFsChecked (sw? : Option Switch) (op : CoreOp)
    (slot : Option SlotId) (extraSlots : List SlotId := []) : UringM Int32 :=
  match sw? with
  | some sw => sw.submitChecked op slot extraSlots
  | none    => UringM.submitChecked op slot SqeFlags.none extraSlots

/-- Query a file's byte size asynchronously via `IORING_OP_STATX` (zero POSIX `stat` syscalls).
    Pass `sw? := some sw` when inside a `Switch` so the op participates in switch cancellation. -/
def statxSize (path : String) (sw? : Option Switch := none) : UringM UInt64 :=
  UringM.withTwoSlots fun pathSlot statSlot => do
    let r ← UringM.getReactor
    let pathBytes := path.toUTF8.push 0
    r.writeSlotBytes pathSlot pathBytes
    let pathAddr ← r.slotAddr pathSlot
    let statAddr ← r.slotAddr statSlot
    let _ ← submitFsChecked sw?
      (.statx atFdcwd pathAddr statAddr statxSizeMask 0) (some statSlot) [pathSlot]
    -- `struct statx.stx_size` is at byte offset 40 (verified by `c/abi_check.c`)
    let statBytes ← r.readSlotBytes statSlot 256
    return decodeUInt64LE statBytes 40

/-- Create a directory asynchronously via `IORING_OP_MKDIRAT`. -/
def mkdir (path : String) (mode : UInt32 := 0o755) (sw? : Option Switch := none) : UringM Unit :=
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    r.writeSlotBytes slot (path.toUTF8.push 0)
    let addr ← r.slotAddr slot
    let _ ← submitFsChecked sw? (.mkdirat atFdcwd addr mode) (some slot)
    pure ()

/-- Remove a file asynchronously via `IORING_OP_UNLINKAT`. -/
def unlink (path : String) (sw? : Option Switch := none) : UringM Unit :=
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    r.writeSlotBytes slot (path.toUTF8.push 0)
    let addr ← r.slotAddr slot
    let _ ← submitFsChecked sw? (.unlinkat atFdcwd addr 0) (some slot)
    pure ()

/-- Remove an empty directory asynchronously via `IORING_OP_UNLINKAT` (`AT_REMOVEDIR`). -/
def rmdir (path : String) (sw? : Option Switch := none) : UringM Unit :=
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    r.writeSlotBytes slot (path.toUTF8.push 0)
    let addr ← r.slotAddr slot
    let _ ← submitFsChecked sw? (.unlinkat atFdcwd addr atRemoveDir) (some slot)
    pure ()

/-- Rename a file or directory asynchronously via `IORING_OP_RENAMEAT`. -/
def rename (oldPath newPath : String) (sw? : Option Switch := none) : UringM Unit :=
  UringM.withTwoSlots fun oldSlot newSlot => do
    let r ← UringM.getReactor
    r.writeSlotBytes oldSlot (oldPath.toUTF8.push 0)
    r.writeSlotBytes newSlot (newPath.toUTF8.push 0)
    let oldAddr ← r.slotAddr oldSlot
    let newAddr ← r.slotAddr newSlot
    let _ ← submitFsChecked sw?
      (.renameat atFdcwd oldAddr atFdcwd newAddr 0) (some oldSlot) [newSlot]
    pure ()

end FS

/-! ### Eio-Inspired Streaming Abstractions (`Flow.Source`, `Flow.Sink`, `Flow.copy`) -/

namespace Flow

/-- High-level streaming byte source reading directly into a registered `SlotId` (zero-copy). -/
class Source (σ : Type) where
  /-- Read up to `maxLen` bytes into `slot`. Returns `0` on EOF. -/
  readIntoSlot : σ → SlotId → UInt32 → UringM Nat

/-- High-level streaming byte sink writing directly from a registered `SlotId` (zero-copy). -/
class Sink (τ : Type) where
  /-- Write all `len` bytes from `slot` (handling short writes internally). -/
  writeFromSlot : τ → SlotId → UInt32 → UringM Unit

/-- Sequential cursor adapter making a positional `File` a `Flow.Source`. -/
structure FileSource where
  file   : File
  offset : IO.Ref UInt64

def FileSource.ofFile (f : File) (startOffset : UInt64 := 0) : UringM FileSource := do
  return { file := f, offset := ← IO.mkRef startOffset }

instance : Source FileSource where
  readIntoSlot fs slot maxLen := do
    let off ← fs.offset.get
    let n ← fs.file.readFixedAt slot maxLen off
    fs.offset.set (off + UInt64.ofNat n)
    return n

/-- Sequential cursor adapter making a positional `File` a `Flow.Sink`. -/
structure FileSink where
  file   : File
  offset : IO.Ref UInt64

def FileSink.ofFile (f : File) (startOffset : UInt64 := 0) : UringM FileSink := do
  return { file := f, offset := ← IO.mkRef startOffset }

instance : Sink FileSink where
  writeFromSlot fs slot len := do
    let off ← fs.offset.get
    fs.file.writeFixedAllAt slot len off
    fs.offset.set (off + len.toUInt64)

instance : Source Socket where
  readIntoSlot sock slot maxLen := sock.recvSlot slot maxLen

instance : Sink Socket where
  writeFromSlot sock slot len := sock.sendSlotAll slot len

/--
  Eio-style `Flow.copy`: streams bytes from any `Source σ` to any `Sink τ` directly
  through a registered `RegionPool` slot with **zero copies into Lean's heap**.
  Returns total bytes transferred.
-/
def copy [Source σ] [Sink τ] (src : σ) (dst : τ) : UringM UInt64 :=
  UringM.withSlot fun slot => do
    let cap ← UringM.bufferSlotSize
    let mut total : UInt64 := 0
    let mut eof := false
    while !eof do
      let n ← Source.readIntoSlot src slot cap
      if n == 0 then
        eof := true
      else
        Sink.writeFromSlot dst slot (UInt32.ofNat n)
        total := total + UInt64.ofNat n
    return total

/--
  Pipelined parallel `File` → `File` zero-copy transfer (`urcp` core):
  Forks `depth` concurrent fibers under a `Switch`, each holding its own registered
  fixed-buffer slot and claiming sequential chunks via a shared offset cursor so
  up to `depth` `IORING_OP_READ_FIXED` / `IORING_OP_WRITE_FIXED` operations execute
  in parallel in batched `io_uring_enter` calls.
-/
def copyFileParallel (src dst : File) (depth : Nat := 16) (direct : Bool := false) : UringM UInt64 := do
  src.checkOpen
  dst.checkOpen
  let totalSize ← src.size
  if !direct then
    dst.truncate totalSize
  if totalSize == 0 then
    dst.truncate 0
    return 0
  let slotSz ← UringM.bufferSlotSize
  let chunkSize := slotSz.toUInt64
  let nextOffsetRef ← IO.mkRef (0 : UInt64)
  let workers := max 1 depth
  Switch.run fun sw => do
    for _ in [:workers] do
      sw.fork do
        UringM.withSlot fun slot => do
          let mut active := true
          while active do
            let off ← nextOffsetRef.modifyGet fun cur =>
              if cur < totalSize then
                let nxt := min totalSize (cur + chunkSize)
                (some (cur, nxt - cur), nxt)
              else
                (none, cur)
            match off with
            | none => active := false
            | some (pos, want64) =>
              let want := want64.toUInt32
              -- For O_DIRECT, align the final chunk length up to 4096B (and truncate to exact
              -- `totalSize` after all workers finish so arbitrary file sizes succeed cleanly).
              let alignLen (n : UInt32) : UInt32 :=
                if direct then
                  let aligned := ((n + 4095) / 4096) * 4096
                  min slotSz aligned
                else n
              let readReqLen := alignLen want
              -- Handle potential short reads within the chunk (bound to inner `sw`)
              let mut got : UInt32 := 0
              let r ← UringM.getReactor
              let baseAddr ← r.slotAddr slot
              while got < want do
                let rem := if direct then alignLen (want - got) else (want - got)
                let req := min rem (readReqLen - got)
                let res ← sw.submitChecked
                  (.readFixed src.fd slot.toBufferIndex (baseAddr + got.toUInt64) req (pos + got.toUInt64))
                  (some slot)
                let n := res.toNatClampNeg.toUInt32
                if n == 0 then
                  throw (IO.userError s!"copyFileParallel: unexpected EOF at offset {pos + got.toUInt64}")
                got := got + n
              let writeLen := alignLen want
              if direct && writeLen > want then
                let padLen := (writeLen - want).toNat
                r.writeSlotBytes slot (ByteArray.mk (Array.replicate padLen 0)) want
              -- Submit writes on inner `sw` as well so sibling errors cancel in-flight writes too
              let mut written : UInt32 := 0
              while written < writeLen do
                let rem := writeLen - written
                let res ← sw.submitChecked
                  (.writeFixed dst.fd slot.toBufferIndex (baseAddr + written.toUInt64) rem (pos + written.toUInt64))
                  (some slot)
                let n := res.toNatClampNeg.toUInt32
                if n == 0 then
                  throw (IO.userError "copyFileParallel: unexpected 0-byte write")
                written := written + n
  if direct then
    dst.truncate totalSize
  return totalSize

end Flow

end Uring
