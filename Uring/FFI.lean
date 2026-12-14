/-
  Uring/FFI.lean

  Lean 4 bindings to the minimal C shim (`c/uring_shim.c`):
    - `RawRing` external class + `LinuxRing` `RingMem` instance
    - `RawRegion` external class (page-aligned pinned fixed-buffer arena)
    - `IORING_REGISTER_BUFFERS` / `IORING_UNREGISTER_BUFFERS`
    - Minimal POSIX fd, pipe, and loopback TCP helpers
-/
import Uring.ABI
import Uring.RingMem

namespace Uring

private opaque RawRingPointed : NonemptyType

/-- Opaque handle wrapping the C `raw_ring_t` external object. -/
def RawRing : Type := RawRingPointed.type

instance : Nonempty RawRing := RawRingPointed.property

private opaque RawRegionPointed : NonemptyType

/-- Opaque handle wrapping the C `raw_region_t` page-aligned mmap'd arena. -/
def RawRegion : Type := RawRegionPointed.type

instance : Nonempty RawRegion := RawRegionPointed.property

private opaque RawBufferRingPointed : NonemptyType

/-- Opaque handle wrapping the C `raw_buf_ring_t` provided buffer ring (`IORING_REGISTER_PBUF_RING`). -/
def RawBufferRing : Type := RawBufferRingPointed.type

instance : Nonempty RawBufferRing := RawBufferRingPointed.property

namespace RawRing

@[extern "lean_uring_setup"]
opaque setup (entries : UInt32) (flags : UInt32 := 0) : IO RawRing

@[extern "lean_uring_close"]
opaque close (ring : @& RawRing) : BaseIO Unit

@[extern "lean_uring_sq_entries"]
opaque sqEntries (ring : @& RawRing) : BaseIO UInt32

@[extern "lean_uring_cq_entries"]
opaque cqEntries (ring : @& RawRing) : BaseIO UInt32

@[extern "lean_uring_features"]
opaque features (ring : @& RawRing) : BaseIO UInt32

@[extern "lean_uring_no_sqarray"]
opaque noSqArray (ring : @& RawRing) : BaseIO Bool

@[extern "lean_uring_sq_load_head_acquire"]
opaque loadSqHeadAcquire (ring : @& RawRing) : BaseIO UInt32

@[extern "lean_uring_sq_store_tail_release"]
opaque storeSqTailRelease (ring : @& RawRing) (val : UInt32) : BaseIO Unit

@[extern "lean_uring_full_fence"]
opaque fullFence (ring : @& RawRing) : BaseIO Unit

@[extern "lean_uring_sq_load_flags_acquire"]
opaque loadSqFlagsAcquire (ring : @& RawRing) : BaseIO UInt32

@[extern "lean_uring_cq_load_tail_acquire"]
opaque loadCqTailAcquire (ring : @& RawRing) : BaseIO UInt32

@[extern "lean_uring_cq_store_head_release"]
opaque storeCqHeadRelease (ring : @& RawRing) (val : UInt32) : BaseIO Unit

@[extern "lean_uring_write_sqe"]
opaque writeSqeRaw
  (ring : @& RawRing)
  (slotIdx : UInt32)
  (opcode : UInt8)
  (flags : UInt8)
  (ioprio : UInt16)
  (fdBits : UInt32)
  (off : UInt64)
  (addr : UInt64)
  (len : UInt32)
  (opFlags : UInt32)
  (userData : UInt64)
  (bufferIndex : UInt16)
  (fileIndex : UInt32) : BaseIO Unit

@[extern "lean_uring_cqe_user_data"]
opaque cqeUserData (ring : @& RawRing) (slotIdx : UInt32) : BaseIO UInt64

@[extern "lean_uring_cqe_res_bits"]
opaque cqeResBits (ring : @& RawRing) (slotIdx : UInt32) : BaseIO UInt32

@[extern "lean_uring_cqe_flags"]
opaque cqeFlags (ring : @& RawRing) (slotIdx : UInt32) : BaseIO UInt32

@[extern "lean_uring_enter"]
opaque enter (ring : @& RawRing) (toSubmit minComplete flags : UInt32) : IO UInt32

@[extern "lean_uring_register_buffers"]
opaque registerBuffers (ring : @& RawRing) (region : @& RawRegion) : IO Unit

@[extern "lean_uring_unregister_buffers"]
opaque unregisterBuffers (ring : @& RawRing) : IO Unit

@[extern "lean_uring_register_files"]
opaque registerFilesRaw (ring : @& RawRing) (fds : @& Array UInt32) : IO Unit

@[extern "lean_uring_unregister_files"]
opaque unregisterFiles (ring : @& RawRing) : IO Unit

@[extern "lean_uring_register_file_alloc_range"]
opaque registerFileAllocRange (ring : @& RawRing) (off len : UInt32) : IO Unit

end RawRing

namespace RawRegion

@[extern "lean_uring_region_alloc"]
opaque alloc (slotCount : UInt32) (slotSize : UInt32) : IO RawRegion

@[extern "lean_uring_region_free"]
opaque free (region : @& RawRegion) : BaseIO Unit

@[extern "lean_uring_region_slot_addr"]
opaque slotAddr (region : @& RawRegion) (slotIdx : UInt32) : BaseIO UInt64

@[extern "lean_uring_region_write_bytes"]
opaque writeBytes (region : @& RawRegion) (slotIdx : UInt32) (offset : UInt32)
    (data : @& ByteArray) : IO Unit

@[extern "lean_uring_region_read_bytes"]
opaque readBytes (region : @& RawRegion) (slotIdx : UInt32) (offset : UInt32)
    (len : UInt32) : IO ByteArray

@[extern "lean_uring_region_zero_bytes"]
opaque zeroBytes (region : @& RawRegion) (slotIdx : UInt32) (offset : UInt32)
    (len : UInt32) : IO Unit

end RawRegion

namespace RawBufferRing

@[extern "lean_uring_buf_ring_create"]
opaque create (ring : @& RawRing) (entries : UInt32) (bufferSize : UInt32) (bgid : UInt16) :
    IO RawBufferRing

@[extern "lean_uring_buf_ring_read"]
opaque readBytes (br : @& RawBufferRing) (bid : UInt16) (len : UInt32) : IO ByteArray

@[extern "lean_uring_buf_ring_recycle"]
opaque recycle (br : @& RawBufferRing) (bid : UInt16) : BaseIO Unit

@[extern "lean_uring_buf_ring_destroy"]
opaque destroy (ring : @& RawRing) (br : @& RawBufferRing) : IO Unit

end RawBufferRing

/- Portable POSIX file/pipe/socket helpers (implemented in `c/uring_shim.c`). -/
namespace Posix

namespace OpenFlags
def rdonly : UInt32 := 0
def wronly : UInt32 := 1
def rdwr   : UInt32 := 2
def creat  : UInt32 := 4
def trunc  : UInt32 := 8
def direct    : UInt32 := 16
def noCloexec : UInt32 := 32  -- required for IORING_OP_OPENAT direct descriptors (no fd table entry)
def dsync     : UInt32 := 64  -- O_DSYNC (per-write data durability barrier, avoids separate FSYNC io-wq punt)
end OpenFlags

@[extern "lean_uring_native_open_flags"]
opaque nativeOpenFlags (portableFlags : UInt32) : BaseIO UInt32

@[extern "lean_uring_open_file"]
private opaque openFileRaw (path : @& String) (flags : UInt32) (mode : UInt32) : IO UInt32

def openFile (path : String) (flags : UInt32) (mode : UInt32 := 0o644) : IO Int32 := do
  return (← openFileRaw path flags mode).toInt32

@[extern "lean_uring_file_size"]
private opaque fileSizeRaw (fdBits : UInt32) : IO UInt64

def fileSize (fd : Int32) : IO UInt64 := fileSizeRaw fd.toUInt32

@[extern "lean_uring_ftruncate"]
private opaque ftruncateRaw (fdBits : UInt32) (size : UInt64) : IO Unit

def ftruncate (fd : Int32) (size : UInt64) : IO Unit := ftruncateRaw fd.toUInt32 size

@[extern "lean_uring_fallocate"]
private opaque fallocateRaw (fdBits : UInt32) (offset : UInt64) (len : UInt64) : IO Unit

/-- Pre-allocate file extents `[offset, offset + len)` via Linux `fallocate(2)` (`mode = 0`),
    eliminating per-append filesystem extent allocation overhead for `O_DIRECT` WAL files. -/
def fallocate (fd : Int32) (offset : UInt64) (len : UInt64) : IO Unit :=
  fallocateRaw fd.toUInt32 offset len

@[extern "lean_uring_close_fd"]
private opaque closeFdRaw (fdBits : UInt32) : IO Unit

def closeFd (fd : Int32) : IO Unit := closeFdRaw fd.toUInt32

@[extern "lean_uring_pipe"]
private opaque pipeRaw (unused : UInt32) : IO UInt64

/-- Create an OS pipe returning `(readFd, writeFd)`. -/
def pipe : IO (Int32 × Int32) := do
  let packed ← pipeRaw 0
  let rfd := (packed >>> 32).toUInt32.toInt32
  let wfd := packed.toUInt32.toInt32
  return (rfd, wfd)

@[extern "lean_uring_tcp_listen"]
private opaque tcpListenRaw (port : UInt16) (backlog : UInt32) : IO UInt64

/-- Create a listening loopback TCP socket (`port = 0` chooses an ephemeral port). -/
def tcpListen (port : UInt16 := 0) (backlog : UInt32 := 128) : IO (Int32 × UInt16) := do
  let packed ← tcpListenRaw port backlog
  let fd := (packed >>> 32).toUInt32.toInt32
  let boundPort := packed.toUInt16
  return (fd, boundPort)

@[extern "lean_uring_tcp_listen_addr"]
private opaque tcpListenAddrRaw (host : @& String) (port : UInt16) (backlog : UInt32) : IO UInt64

/-- Bind and listen on an IPv4 (`"127.0.0.1"`, `"0.0.0.0"`) or IPv6 (`"::1"`, `"::"`) address. -/
def tcpListenAddr (host : String := "127.0.0.1") (port : UInt16 := 0) (backlog : UInt32 := 128) :
    IO (Int32 × UInt16) := do
  let packed ← tcpListenAddrRaw host port backlog
  let fd := (packed >>> 32).toUInt32.toInt32
  let boundPort := packed.toUInt16
  return (fd, boundPort)

@[extern "lean_uring_tcp_socket"]
private opaque tcpSocketRaw (isIpv6 : UInt8) : IO UInt32

/-- Create an unconnected TCP socket (`AF_INET` or `AF_INET6`) for async `IORING_OP_CONNECT`. -/
def tcpSocket (isIpv6 : Bool := false) : IO Int32 := do
  return (← tcpSocketRaw (if isIpv6 then 1 else 0)).toInt32

@[extern "lean_uring_encode_sockaddr"]
private opaque encodeSockaddrRaw (host : @& String) (port : UInt16) : IO ByteArray

/-- Encode a numeric IPv4 or IPv6 host + port into a raw `sockaddr_in` (16B) or `sockaddr_in6` (28B). -/
def encodeSockaddr (host : String) (port : UInt16) : IO ByteArray :=
  encodeSockaddrRaw host port

@[extern "lean_uring_tcp_connect_loopback"]
private opaque tcpConnectRaw (port : UInt16) : IO UInt32

/-- Connect a TCP client socket to `127.0.0.1:port`. -/
def tcpConnectLoopback (port : UInt16) : IO Int32 := do
  return (← tcpConnectRaw port).toInt32

@[extern "lean_uring_eventfd_create"]
private opaque eventfdCreateRaw (unused : UInt32) : IO UInt32

/-- Create a non-blocking Linux `eventfd` for waking a sleeping `io_uring` reactor thread. -/
def eventfdCreate : IO Int32 := do
  return (← eventfdCreateRaw 0).toInt32

@[extern "lean_uring_eventfd_signal"]
private opaque eventfdSignalRaw (fdBits : UInt32) : IO Unit

/-- Signal an `eventfd` by writing `1 : UInt64`. -/
def eventfdSignal (fd : Int32) : IO Unit := eventfdSignalRaw fd.toUInt32

@[extern "lean_uring_current_tid"]
private opaque currentTidRaw (unused : UInt32) : BaseIO UInt64

/-- Return an opaque identifier for the calling OS thread (`pthread_self()` on Linux). -/
def currentThreadId : BaseIO UInt64 := currentTidRaw 0

@[extern "lean_uring_set_tcp_nodelay"]
private opaque setTcpNoDelayRaw (fdBits : UInt32) (enable : UInt8) : IO Unit

/-- Enable or disable `TCP_NODELAY` (Nagle's algorithm) on a TCP socket file descriptor. -/
def setTcpNoDelay (fd : Int32) (enable : Bool := true) : IO Unit :=
  setTcpNoDelayRaw fd.toUInt32 (if enable then 1 else 0)

@[extern "lean_uring_ignore_sigpipe"]
private opaque ignoreSigpipeRaw (unused : UInt32) : IO Unit

/-- Install `SIG_IGN` for `SIGPIPE` so writes/sends to closed sockets return `-EPIPE` instead of terminating the process. -/
def ignoreSigpipe : IO Unit := ignoreSigpipeRaw 0

@[extern "lean_uring_signalfd_term_int"]
private opaque signalfdTermIntRaw (unused : UInt32) : IO UInt32

/-- Install an async-signal-safe `SIGTERM`/`SIGINT` `sigaction` handler backed by an internal
    Linux `eventfd` and return a close-on-exec duplicate descriptor suitable for arming
    `IORING_OP_READ` (`≥ 8` bytes) in an `io_uring` event loop. Safe even when Lean 4's runtime
    has already spawned background worker threads before `main`. -/
def signalfdTermInt : IO Int32 := do
  return (← signalfdTermIntRaw 0).toInt32

end Posix

/-- Validated Linux `io_uring` handle pairing `RawRing` with verified `RingGeometry`. -/
structure LinuxRing where
  /-- Opaque handle to the `mmap`ed C `uring_ring_t` ring descriptor. -/
  raw      : RawRing
  /-- Validated Submission Queue power-of-two geometry. -/
  sqGeometry   : RingGeometry
  /-- Validated Completion Queue power-of-two geometry. -/
  cqGeometry   : RingGeometry
  /-- Kernel feature bitmask reported by `io_uring_setup` (`IORING_FEAT_*`). -/
  features : UInt32
  /-- True when the kernel enabled `IORING_SETUP_NO_SQARRAY` (Linux ≥ 6.6). -/
  noSqArray  : Bool

namespace LinuxRing

/-- Open a new Linux `io_uring` instance with `entries` SQ slots and optional `IORING_SETUP_*` flags. -/
def openRing (entries : UInt32) (flags : UInt32 := 0) : IO LinuxRing := do
  let raw ← RawRing.setup entries flags
  let sqE ← RawRing.sqEntries raw
  let cqE ← RawRing.cqEntries raw
  let feats ← RawRing.features raw
  let noArr ← RawRing.noSqArray raw
  let some sqG := RingGeometry.ofEntries? sqE
    | do RawRing.close raw; throw (IO.userError s!"Unsupported sq_entries={sqE}")
  let some cqG := RingGeometry.ofEntries? cqE
    | do RawRing.close raw; throw (IO.userError s!"Unsupported cq_entries={cqE}")
  return { raw := raw, sqGeometry := sqG, cqGeometry := cqG, features := feats, noSqArray := noArr }

def registerBuffers (r : LinuxRing) (reg : RawRegion) : IO Unit :=
  RawRing.registerBuffers r.raw reg

def unregisterBuffers (r : LinuxRing) : IO Unit :=
  RawRing.unregisterBuffers r.raw

def registerFiles (r : LinuxRing) (fds : Array Int32) : IO Unit :=
  RawRing.registerFilesRaw r.raw (fds.map Int32.toUInt32)

def unregisterFiles (r : LinuxRing) : IO Unit :=
  RawRing.unregisterFiles r.raw

/-- Configure the kernel auto-allocation range `[off, off + len)` for `IORING_FILE_INDEX_ALLOC`. -/
def registerFileAllocRange (r : LinuxRing) (off len : UInt32) : IO Unit :=
  RawRing.registerFileAllocRange r.raw off len

def close (r : LinuxRing) : BaseIO Unit :=
  RawRing.close r.raw

end LinuxRing

abbrev LinuxM := ReaderT LinuxRing IO

/-- Execute a `LinuxM` ring action against a concrete `LinuxRing` inside `IO`. -/
def LinuxM.exec (ring : LinuxRing) (act : LinuxM α) : IO α := act.run ring

instance : RingMem LinuxM where
  sqGeometry := return (← read).sqGeometry
  cqGeometry := return (← read).cqGeometry
  loadSqHeadAcquire := do RawRing.loadSqHeadAcquire (← read).raw
  storeSqTailRelease v := do RawRing.storeSqTailRelease (← read).raw v
  fullFence := do RawRing.fullFence (← read).raw
  loadSqFlagsAcquire := do RawRing.loadSqFlagsAcquire (← read).raw
  loadCqTailAcquire := do RawRing.loadCqTailAcquire (← read).raw
  storeCqHeadRelease v := do RawRing.storeCqHeadRelease (← read).raw v
  writeSqe slotIdx sqe := do
    RawRing.writeSqeRaw (← read).raw slotIdx
      sqe.opcode sqe.flags sqe.ioprio sqe.fd.toUInt32
      sqe.off sqe.addr sqe.len sqe.opFlags sqe.userData sqe.bufferIndex sqe.fileIndex
  readCqe slotIdx := do
    let raw := (← read).raw
    let ud ← RawRing.cqeUserData raw slotIdx
    let resBits ← RawRing.cqeResBits raw slotIdx
    let flags ← RawRing.cqeFlags raw slotIdx
    return { userData := ud, res := resBits.toInt32, flags := flags }
  enter toSubmit minComplete flags := do
    let raw := (← read).raw
    try
      let n ← RawRing.enter raw toSubmit minComplete flags
      return .ok n
    catch e =>
      return .error (toString e)

end Uring
