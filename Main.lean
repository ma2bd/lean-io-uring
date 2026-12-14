/-
  Main.lean

  M0 + M1 verification & integration test suite:
    - M0: Sim FIFO/LIFO/CQ-overflow + Linux 1,000 batched NOPs
    - M1.1: CoreEngine + generational InFlightTable out-of-order stress & ABA rejection
    - M1.2: Linux file IORING_OP_WRITE / IORING_OP_READ / IORING_OP_CLOSE
    - M1.3: Linux RegionPool + IORING_REGISTER_BUFFERS + pipelined WRITE_FIXED / READ_FIXED
    - M1.4: Linux loopback TCP IORING_OP_ACCEPT / SEND / RECV / CLOSE
    - M1.5: Linux pipe IORING_OP_ASYNC_CANCEL + buffer ownership enforcement
-/
import Std.Async.Timer
import Uring

open Uring

/-- Helper: unwrap an `Except String α` inside any `MonadLiftT IO m`. -/
private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a    => return a
  | .error e => throw (IO.userError s!"{label}: {e}")

/-- Helper: submit + wait until `target` completions have been reaped from `CoreEngine`. -/
private def drainUntil {α : Type} (eng : CoreEngine α) (target : Nat) :
    LinuxM (List (CompletedOp α) × CoreEngine α) := do
  let mut cur := eng
  let mut collected : List (CompletedOp α) := []
  let mut guard : Nat := 100
  while collected.length < target && guard > 0 do
    guard := guard - 1
    let need := UInt32.ofNat (target - collected.length)
    match ← cur.flush need with
    | .error e => throw (IO.userError s!"drainUntil.flush: {e}")
    | .ok (_, cur') => cur := cur'
    match ← cur.reapAll with
    | .error e => throw (IO.userError s!"drainUntil.reapAll: {e}")
    | .ok (batch, cur') =>
      cur := cur'
      collected := collected ++ batch
  if collected.length < target then
    throw (IO.userError s!"drainUntil: timed out waiting for {target} CQEs (got {collected.length})")
  return (collected, cur)

/-- M0 generic NOP round-trip driver over any `RingMem`. -/
def runNopRoundTrip {m : Type → Type} [Monad m] [RingMem m]
    (totalOps batchSize : Nat) : m (Except String Nat) := do
  let mut st ← RingState.init
  let mut submitted : Nat := 0
  let mut reaped : Nat := 0
  let mut seen : Array Bool := Array.replicate totalOps false
  let mut guard : Nat := totalOps * 10 + 100

  while reaped < totalOps && guard > 0 do
    guard := guard - 1
    let mut pushedThisRound : Nat := 0
    while submitted < totalOps && pushedThisRound < batchSize do
      let tok := UserData.pack (UInt64.ofNat (submitted + 1)) (UInt16.ofNat submitted)
      match ← st.tryPushSqe (RawSqe.nop tok) with
      | some st' =>
        st := st'
        submitted := submitted + 1
        pushedThisRound := pushedThisRound + 1
      | none => break

    let minComplete : UInt32 := if submitted > reaped then 1 else 0
    match ← st.submitAndWait minComplete with
    | .error e => return .error s!"submitAndWait failed: {e}"
    | .ok (_, st') => st := st'

    let mut draining := true
    while draining do
      match ← st.tryPopCqe with
      | none => draining := false
      | some (cqe, st') =>
        st := st'
        if !cqe.isOk then
          return .error s!"NOP failed with res={cqe.res}"
        let idx := (UserData.slotIndex cqe.userData).toNat
        let expectedGen := UInt64.ofNat (idx + 1)
        if UserData.generation cqe.userData != expectedGen then
          return .error s!"Corrupted generation for slot {idx}"
        if h : idx < seen.size then
          if seen[idx] then
            return .error s!"Duplicate CQE for token {idx}"
          seen := seen.set idx true
          reaped := reaped + 1
        else
          return .error s!"Out-of-range user_data slot {idx}"

  if reaped != totalOps then
    return .error s!"Expected {totalOps} completions, got {reaped}"
  return .ok reaped

/-- M1.1: CoreEngine + generational InFlightTable out-of-order stress & ABA check on SimM. -/
def testCoreEngineSim : IO Unit := do
  let g8 : RingGeometry := ⟨3, by decide, by decide⟩
  let g16 : RingGeometry := ⟨4, by decide, by decide⟩
  let driver : SimM (Except String Nat) := do
    let mut eng ← CoreEngine.init (α := Nat)
    let mut seen : Array Bool := Array.replicate 200 false
    let mut nextId : Nat := 0
    let mut totalReaped : Nat := 0
    let mut firstTok : UInt64 := 0

    while totalReaped < 200 do
      let mut pushed := 0
      while nextId < 200 && pushed < 8 do
        match ← eng.submitOp .nop nextId with
        | .error e => return .error e
        | .ok (tok, eng') =>
          if nextId == 0 then firstTok := tok
          eng := eng'
          nextId := nextId + 1
          pushed := pushed + 1

      match ← eng.flush 1 with
      | .error e => return .error e
      | .ok (_, eng') => eng := eng'

      match ← eng.reapAll with
      | .error e => return .error e
      | .ok (comps, eng') =>
        eng := eng'
        for comp in comps do
          if !comp.cqe.isOk then return .error s!"Sim NOP failed: {comp.cqe.res}"
          let pid := comp.entry.payload
          if h : pid < seen.size then
            if seen[pid] then return .error s!"Duplicate payload {pid}"
            seen := seen.set pid true
            totalReaped := totalReaped + 1
          else
            return .error s!"Payload {pid} out of bounds"

    if eng.inFlightCount != 0 then
      return .error s!"Expected 0 in-flight at end, got {eng.inFlightCount}"

    -- ABA test: re-completing stale `firstTok` (old generation) MUST be rejected!
    match eng.table.complete firstTok with
    | .ok _ => return .error "ABA bug: stale generational token was accepted!"
    | .error _ => return .ok totalReaped

  let (res, _) := driver.run (SimWorld.init g8 g16 .lifo)
  let n ← expectOk "CoreEngine Sim LIFO + ABA" res
  IO.println s!"[PASS] M1.1 CoreEngine LIFO stress + generational ABA rejection (ops={n})"

/-- M1.2: Linux file IORING_OP_WRITE, IORING_OP_READ, and IORING_OP_CLOSE. -/
def testLinuxFileRW : IO Unit := do
  let path := "/tmp/lean_uring_m1_rw.bin"
  let payload := "Hello from lean-io-uring M1 (read/write/close over shared SQ/CQ rings)!".toUTF8
  let ring ← LinuxRing.openRing 16
  let pool0 ← RegionPool.create 2 4096
  let some (wSlot, pool1) := pool0.alloc | throw (IO.userError "alloc wSlot failed")
  let some (rSlot, pool2) := pool1.alloc | throw (IO.userError "alloc rSlot failed")

  let _ ← expectOk "writeBytes" (← pool2.writeBytes wSlot payload)
  let wAddr ← pool2.slotAddr wSlot
  let rAddr ← pool2.slotAddr rSlot

  let fd ← Posix.openFile path (Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc)
  let poolDone ← (show LinuxM RegionPool from do
    let mut pool := pool2
    let mut eng ← CoreEngine.init (α := String)
    -- 1. WRITE
    let (wTok, eng1) ← expectOk "submit write" (← eng.submitOp (.write fd wAddr payload.size.toUInt32 0) "write" (some wSlot))
    pool ← expectOk "markInFlight wSlot" (pool.markInFlight wSlot wTok)
    let (wComps, eng2) ← drainUntil eng1 1
    let wComp := wComps[0]!
    if wComp.cqe.res.toInt != payload.size then
      throw (IO.userError s!"write returned {wComp.cqe.res}, expected {payload.size}")
    pool ← expectOk "reclaim wSlot" (pool.reclaimFromKernel wSlot wTok)

    -- 2. READ back at offset 0
    let (rTok, eng3) ← expectOk "submit read" (← eng2.submitOp (.read fd rAddr payload.size.toUInt32 0) "read" (some rSlot))
    pool ← expectOk "markInFlight rSlot" (pool.markInFlight rSlot rTok)
    let (rComps, eng4) ← drainUntil eng3 1
    let rComp := rComps[0]!
    if rComp.cqe.res.toInt != payload.size then
      throw (IO.userError s!"read returned {rComp.cqe.res}, expected {payload.size}")
    pool ← expectOk "reclaim rSlot" (pool.reclaimFromKernel rSlot rTok)

    -- 3. Verify bytes match
    let readBack ← expectOk "readBytes" (← pool.readBytes rSlot payload.size.toUInt32)
    if readBack != payload then
      throw (IO.userError "M1.2 payload mismatch!")

    -- 4. CLOSE fd via IORING_OP_CLOSE
    let (_, eng5) ← expectOk "submit close" (← eng4.submitOp (.close fd) "close")
    let (cComps, eng6) ← drainUntil eng5 1
    if !cComps[0]!.cqe.isOk then
      throw (IO.userError s!"close failed: {cComps[0]!.cqe.res}")
    if eng6.inFlightCount != 0 then
      throw (IO.userError "inFlightCount != 0 after close")
    return pool
  ).run ring

  let pool3 ← expectOk "release wSlot" (poolDone.release wSlot)
  let pool4 ← expectOk "release rSlot" (pool3.release rSlot)
  pool4.destroy
  ring.close
  IO.println s!"[PASS] M1.2 Linux file WRITE + READ + CLOSE ({payload.size} bytes verified)"

/-- M1.3: Linux RegionPool + IORING_REGISTER_BUFFERS + pipelined WRITE_FIXED / READ_FIXED. -/
def testLinuxFixedBuffers : IO Unit := do
  let path := "/tmp/lean_uring_m1_fixed.bin"
  let numChunks : Nat := 8
  let chunkSize : UInt32 := 4096
  let ring ← LinuxRing.openRing 32
  let mut pool0 ← RegionPool.create (UInt32.ofNat numChunks) chunkSize
  pool0 ← pool0.register ring

  let fd ← Posix.openFile path (Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc)

  -- Check out all 8 slots and fill each with a distinct deterministic pattern
  let mut slots : Array SlotId := #[]
  for i in [:numChunks] do
    let some (s, pool') := pool0.alloc | throw (IO.userError s!"alloc slot {i} failed")
    pool0 := pool'
    slots := slots.push s
    let mut buf := ByteArray.emptyWithCapacity chunkSize.toNat
    for j in [:chunkSize.toNat] do
      buf := buf.push (UInt8.ofNat ((i * 37 + j) % 251))
    let _ ← expectOk s!"writeBytes chunk {i}" (← pool0.writeBytes s buf)

  let poolDone ← (show LinuxM RegionPool from do
    let mut pool := pool0
    let mut eng ← CoreEngine.init (α := Nat)
    -- Submit all 8 WRITE_FIXED ops in ONE batched io_uring_enter!
    for i in [:numChunks] do
      let s := slots[i]!
      let addr ← pool.slotAddr s
      let off := UInt64.ofNat (i * chunkSize.toNat)
      let (tok, eng') ← expectOk s!"submit writeFixed {i}"
        (← eng.submitOp (.writeFixed fd s.toBufferIndex addr chunkSize off) i (some s))
      eng := eng'
      pool ← expectOk s!"markInFlight writeFixed {i}" (pool.markInFlight s tok)

    let (wComps, eng1) ← drainUntil eng numChunks
    eng := eng1
    for c in wComps do
      if c.cqe.res.toInt != chunkSize.toNat then
        throw (IO.userError s!"writeFixed chunk {c.entry.payload} returned {c.cqe.res}")
      let some s := c.entry.bufferSlot | throw (IO.userError "missing bufferSlot")
      pool ← expectOk "reclaim writeFixed" (pool.reclaimFromKernel s c.token)

    -- Zero out all 8 slots, then read back in reverse slot assignment via batched READ_FIXED!
    let zeros := ByteArray.mk (Array.replicate chunkSize.toNat 0)
    for s in slots do
      let _ ← expectOk "zero slot" (← pool.writeBytes s zeros)

    for i in [:numChunks] do
      let s := slots[numChunks - 1 - i]!
      let addr ← pool.slotAddr s
      let off := UInt64.ofNat (i * chunkSize.toNat)
      let (tok, eng') ← expectOk s!"submit readFixed {i}"
        (← eng.submitOp (.readFixed fd s.toBufferIndex addr chunkSize off) i (some s))
      eng := eng'
      pool ← expectOk s!"markInFlight readFixed {i}" (pool.markInFlight s tok)

    let (rComps, eng2) ← drainUntil eng numChunks
    eng := eng2
    for c in rComps do
      if c.cqe.res.toInt != chunkSize.toNat then
        throw (IO.userError s!"readFixed chunk {c.entry.payload} returned {c.cqe.res}")
      let some s := c.entry.bufferSlot | throw (IO.userError "missing bufferSlot")
      pool ← expectOk "reclaim readFixed" (pool.reclaimFromKernel s c.token)
      let bs ← expectOk "readBytes fixed" (← pool.readBytes s chunkSize)
      let chunkIdx := c.entry.payload
      for j in [:chunkSize.toNat] do
        let expected := UInt8.ofNat ((chunkIdx * 37 + j) % 251)
        if bs[j]! != expected then
          throw (IO.userError s!"fixed chunk {chunkIdx} byte {j} mismatch")

    -- Close fd via IORING_OP_CLOSE
    let (_, eng3) ← expectOk "submit close" (← eng.submitOp (.close fd) 999)
    let (cComps, eng4) ← drainUntil eng3 1
    if !cComps[0]!.cqe.isOk then
      throw (IO.userError s!"close failed: {cComps[0]!.cqe.res}")
    if eng4.inFlightCount != 0 then
      throw (IO.userError "inFlightCount != 0")
    return pool
  ).run ring

  let mut poolFinal := poolDone
  for s in slots do
    poolFinal ← expectOk "release fixed slot" (poolFinal.release s)
  if poolFinal.state.freeCount != numChunks || poolFinal.state.inFlightCount != 0 then
    throw (IO.userError "RegionPool slot leak detected!")
  poolFinal ← poolFinal.unregister ring
  poolFinal.destroy
  ring.close
  IO.println s!"[PASS] M1.3 Linux IORING_REGISTER_BUFFERS + batched WRITE_FIXED/READ_FIXED ({numChunks * chunkSize.toNat} bytes)"

/-- M1.4: Linux loopback TCP IORING_OP_ACCEPT + SEND + RECV + CLOSE. -/
def testLinuxTcpSockets : IO Unit := do
  let ring ← LinuxRing.openRing 16
  let pool0 ← RegionPool.create 2 1024
  let some (txSlot, pool1) := pool0.alloc | throw (IO.userError "alloc txSlot failed")
  let some (rxSlot, pool2) := pool1.alloc | throw (IO.userError "alloc rxSlot failed")

  let msg := "PING_LEAN_IO_URING_TCP_M1".toUTF8
  let _ ← expectOk "writeBytes tcp msg" (← pool2.writeBytes txSlot msg)
  let txAddr ← pool2.slotAddr txSlot
  let rxAddr ← pool2.slotAddr rxSlot

  let (listenFd, port) ← Posix.tcpListen 0 16

  let poolDone ← (show LinuxM RegionPool from do
    let mut pool := pool2
    let mut eng ← CoreEngine.init (α := String)
    -- 1. Post ACCEPT SQE and flush (non-blocking), then connect client on loopback
    let (_, eng1) ← expectOk "submit accept" (← eng.submitOp (.accept listenFd) "accept")
    let (_, eng2) ← expectOk "flush accept" (← eng1.flush 0)
    let clientFd ← Posix.tcpConnectLoopback port
    let (aComps, eng3) ← drainUntil eng2 1
    if !aComps[0]!.cqe.isOk then
      throw (IO.userError s!"accept failed: {aComps[0]!.cqe.res}")
    let serverFd := aComps[0]!.cqe.res

    -- 2. Submit client SEND + server RECV in the SAME batch!
    let (sTok, eng4) ← expectOk "submit send" (← eng3.submitOp (.send clientFd txAddr msg.size.toUInt32) "send" (some txSlot))
    pool ← expectOk "markInFlight txSlot" (pool.markInFlight txSlot sTok)
    let (rTok, eng5) ← expectOk "submit recv" (← eng4.submitOp (.recv serverFd rxAddr 1024) "recv" (some rxSlot))
    pool ← expectOk "markInFlight rxSlot" (pool.markInFlight rxSlot rTok)

    let (ioComps, eng6) ← drainUntil eng5 2
    let mut recvBytes : Nat := 0
    for c in ioComps do
      if !c.cqe.isOk then
        throw (IO.userError s!"TCP {c.entry.payload} failed: {c.cqe.res}")
      let some s := c.entry.bufferSlot | throw (IO.userError "missing bufferSlot")
      pool ← expectOk s!"reclaim {c.entry.payload}" (pool.reclaimFromKernel s c.token)
      if c.entry.payload == "recv" then
        recvBytes := c.cqe.res.toNatClampNeg

    if recvBytes != msg.size then
      throw (IO.userError s!"TCP recv got {recvBytes} bytes, expected {msg.size}")
    let received ← expectOk "readBytes tcp rx" (← pool.readBytes rxSlot recvBytes.toUInt32)
    if received != msg then
      throw (IO.userError "TCP payload mismatch!")

    -- 3. Close all three sockets in a single batched IORING_OP_CLOSE!
    let (_, eng7) ← expectOk "close serverFd" (← eng6.submitOp (.close serverFd) "close_srv")
    let (_, eng8) ← expectOk "close clientFd" (← eng7.submitOp (.close clientFd) "close_cli")
    let (_, eng9) ← expectOk "close listenFd" (← eng8.submitOp (.close listenFd) "close_lst")
    let (clComps, eng10) ← drainUntil eng9 3
    for c in clComps do
      if !c.cqe.isOk then
        throw (IO.userError s!"TCP {c.entry.payload} failed: {c.cqe.res}")
    if eng10.inFlightCount != 0 then
      throw (IO.userError "TCP inFlightCount != 0")
    return pool
  ).run ring

  let pool3 ← expectOk "release txSlot" (poolDone.release txSlot)
  let pool4 ← expectOk "release rxSlot" (pool3.release rxSlot)
  pool4.destroy
  ring.close
  IO.println s!"[PASS] M1.4 Linux TCP ACCEPT + SEND + RECV + CLOSE (port={port}, {msg.size} bytes echoed)"

/-- M1.5: Linux pipe IORING_OP_ASYNC_CANCEL + buffer ownership protection until CQE drain. -/
def testLinuxAsyncCancel : IO Unit := do
  let ring ← LinuxRing.openRing 16
  let pool0 ← RegionPool.create 1 1024
  let some (slot, pool1) := pool0.alloc | throw (IO.userError "alloc cancel slot failed")
  let addr ← pool1.slotAddr slot
  let (rfd, wfd) ← Posix.pipe

  let poolDone ← (show LinuxM RegionPool from do
    let mut pool := pool1
    let mut eng ← CoreEngine.init (α := String)
    -- 1. Submit a blocking READ on empty pipe (offset = 0)
    let (readTok, eng1) ← expectOk "submit pipe read"
      (← eng.submitOp (.read rfd addr 128 0) "pipe_read" (some slot))
    pool ← expectOk "markInFlight pipe read" (pool.markInFlight slot readTok)
    let (_, eng2) ← expectOk "flush pipe read" (← eng1.flush 0)

    -- 2. Verify RegionPool REJECTS userspace access while slot is kernelInFlight!
    match ← pool.readBytes slot 16 with
    | .ok _ => throw (IO.userError "Ownership violation: readBytes succeeded while kernelInFlight!")
    | .error _ => pure ()

    -- 3. Submit IORING_OP_ASYNC_CANCEL targeting `readTok`
    let (_, eng3) ← expectOk "submit asyncCancel" (← eng2.submitCancel readTok "cancel")
    pool ← expectOk "markCancelling" (pool.markCancelling slot readTok)

    -- 4. Verify RegionPool STILL rejects userspace access while cancelling (before CQE drain)!
    match ← pool.readBytes slot 16 with
    | .ok _ => throw (IO.userError "Ownership violation: readBytes succeeded while cancelling!")
    | .error _ => pure ()

    -- 5. Wait for BOTH CQEs (cancel CQE + original read CQE with -ECANCELED)
    let (comps, eng4) ← drainUntil eng3 2
    let mut sawCanceledRead := false
    let mut sawCancelOk := false
    for c in comps do
      if c.token == readTok then
        if c.cqe.errno? == some Errno.ecanceled then
          sawCanceledRead := true
        else
          throw (IO.userError s!"Expected -ECANCELED for pipe read, got res={c.cqe.res}")
        pool ← expectOk "reclaim canceled slot" (pool.reclaimFromKernel slot readTok)
      else if c.entry.payload == "cancel" then
        if c.cqe.isOk then
          sawCancelOk := true
        else
          throw (IO.userError s!"asyncCancel returned error res={c.cqe.res}")

    if !sawCanceledRead || !sawCancelOk then
      throw (IO.userError s!"Missing expected cancel CQEs (read={sawCanceledRead}, cancel={sawCancelOk})")

    -- 6. Now that CQE has drained and ownership is reclaimed, userspace access succeeds!
    let _ ← expectOk "readBytes after drain" (← pool.readBytes slot 16)

    -- 7. Close both pipe endpoints via IORING_OP_CLOSE
    let (_, eng5) ← expectOk "close rfd" (← eng4.submitOp (.close rfd) "close_r")
    let (_, eng6) ← expectOk "close wfd" (← eng5.submitOp (.close wfd) "close_w")
    let (clComps, eng7) ← drainUntil eng6 2
    for c in clComps do
      if !c.cqe.isOk then throw (IO.userError s!"pipe close failed: {c.cqe.res}")
    if eng7.inFlightCount != 0 then
      throw (IO.userError "cancel test inFlightCount != 0")
    return pool
  ).run ring

  let pool2 ← expectOk "release cancel slot" (poolDone.release slot)
  pool2.destroy
  ring.close
  IO.println "[PASS] M1.5 Linux pipe IORING_OP_ASYNC_CANCEL + buffer ownership drain (-ECANCELED verified)"

/-- M2.1: Eio-style `Flow.copy` (FileSource → FileSink) with zero-copy fixed buffers. -/
def testM2FlowCopyFile : IO Unit := do
  let srcPath := "/tmp/lean_uring_m2_src.bin"
  let dstPath := "/tmp/lean_uring_m2_dst.bin"
  let totalBytes : Nat := 131072 -- 128 KiB (8 × 16 KiB chunks)
  let mut payload := ByteArray.emptyWithCapacity totalBytes
  for i in [:totalBytes] do
    payload := payload.push (UInt8.ofNat ((i * 31 + 17) % 251))

  let copied ← Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 16384) do
    Switch.run fun sw => do
      let fSrcW ← File.openWrite sw srcPath
      fSrcW.writeAt payload 0
      fSrcW.close

      let fSrc ← File.openRead sw srcPath
      let fDst ← File.openWrite sw dstPath
      let src ← Flow.FileSource.ofFile fSrc
      let dst ← Flow.FileSink.ofFile fDst
      Flow.copy src dst

  if copied.toNat != totalBytes then
    throw (IO.userError s!"M2.1 Flow.copy transferred {copied} bytes, expected {totalBytes}")
  let readBack ← IO.FS.readBinFile dstPath
  if readBack != payload then
    throw (IO.userError "M2.1 Flow.copy content mismatch!")
  IO.println s!"[PASS] M2.1 Eio-style Flow.copy FileSource → FileSink ({copied} bytes verified)"

/-- M2.2: Pipelined parallel `Flow.copyFileParallel` (1 MiB, depth=8 concurrent fibers). -/
def testM2ParallelFileCopy : IO Unit := do
  let srcPath := "/tmp/lean_uring_m2_par_src.bin"
  let dstPath := "/tmp/lean_uring_m2_par_dst.bin"
  let totalBytes : Nat := 1048576 -- 1 MiB
  let mut payload := ByteArray.emptyWithCapacity totalBytes
  for i in [:totalBytes] do
    payload := payload.push (UInt8.ofNat ((i * 13 + 7) % 253))
  IO.FS.writeBinFile srcPath payload

  let copied ← Reactor.run (entries := 64) (bufferSlots := 16) (bufferSize := 65536) do
    Switch.run fun sw => do
      let fSrc ← File.openRead sw srcPath
      let fDst ← File.openWrite sw dstPath
      Flow.copyFileParallel fSrc fDst (depth := 8)

  if copied.toNat != totalBytes then
    throw (IO.userError s!"M2.2 copyFileParallel returned {copied}, expected {totalBytes}")
  let readBack ← IO.FS.readBinFile dstPath
  if readBack != payload then
    throw (IO.userError "M2.2 copyFileParallel content mismatch!")
  IO.println s!"[PASS] M2.2 Pipelined Flow.copyFileParallel (1 MiB, depth=8 concurrent fibers verified)"

/-- M2.3: Structured concurrency TCP echo server (4 concurrent clients + `Switch.fork`). -/
def testM2ConcurrentTcpEcho : IO Unit := do
  let numClients : Nat := 4
  let echoedCount ← Reactor.run (entries := 64) (bufferSlots := 16) (bufferSize := 4096) do
    Switch.run fun sw => do
      let listener ← Listener.bindLoopback sw 0 32
      let doneCountRef ← IO.mkRef (0 : Nat)

      -- Fork server accept loop handling `numClients` connections concurrently
      sw.fork do
        Switch.run fun srvSw => do
          for _ in [:numClients] do
            let conn ← listener.accept srvSw
            srvSw.fork do
              -- Echo one message back using zero-copy recv/send
              let req ← conn.recv 1024
              if req.size > 0 then
                conn.sendAll req
              conn.close

      -- Fork `numClients` concurrent client fibers
      for i in [:numClients] do
        sw.fork do
          Switch.run fun cliSw => do
            let sock ← Socket.connectLoopback cliSw listener.port
            let msg := s!"hello-from-concurrent-fiber-{i}".toUTF8
            sock.sendAll msg
            let reply ← sock.recv 1024
            if reply != msg then
              throw (IO.userError s!"M2.3 client {i} echo mismatch")
            doneCountRef.modify (· + 1)

      -- Yield once to let forks run; Switch.run waits for all children automatically
      UringM.yield
      return doneCountRef
  let n ← echoedCount.get
  if n != numClients then
    throw (IO.userError s!"M2.3 expected {numClients} echoes, got {n}")
  IO.println s!"[PASS] M2.3 Structured concurrency TCP echo ({n} concurrent clients via Switch.fork)"

/-- M2.4: `Switch` automatic cancellation & drain when a sibling fiber throws an error. -/
def testM2SwitchCancelOnError : IO Unit := do
  let (rfd, wfd) ← Posix.pipe
  let cleanupRanRef ← IO.mkRef false
  let childDrainedRef ← IO.mkRef false

  let caught ← Reactor.run (entries := 32) (bufferSlots := 4) (bufferSize := 1024) do
    try
      Switch.run fun sw => do
        sw.onRelease (do
          let _ ← UringM.submitOp (.close rfd)
          let _ ← UringM.submitOp (.close wfd)
          cleanupRanRef.set true)

        -- Fork a fiber blocked indefinitely on reading from the empty pipe
        sw.fork do
          UringM.withSlot fun slot => do
            let r ← UringM.getReactor
            let addr ← r.slotAddr slot
            let cqe ← sw.submitOp (.read rfd addr 64 0) (some slot)
            if cqe.errno? == some Errno.ecanceled then
              childDrainedRef.set true

        -- Yield so the blocked pipe read is submitted to the kernel, then fail!
        UringM.yield
        throw (IO.userError "intentional sibling failure")
      return false
    catch e =>
      return toString e == "intentional sibling failure"

  let cleanupRan ← cleanupRanRef.get
  let childDrained ← childDrainedRef.get
  if !caught || !cleanupRan || !childDrained then
    throw (IO.userError s!"M2.4 failed (caught={caught}, cleanup={cleanupRan}, childDrained={childDrained})")
  IO.println "[PASS] M2.4 Switch cancellation & drain on sibling error (-ECANCELED + LIFO cleanup)"

/-- M2.5: `AsyncRing` multi-threaded `IO.Promise` / `Task` bridge (50 concurrent worker Tasks). -/
def testM2AsyncRingBridge : IO Unit := do
  let ar ← AsyncRing.start 64
  try
    let mut tasks : Array (Task (Except IO.Error RawCqe)) := #[]
    for _ in [:50] do
      let t ← ar.submitTask .nop
      tasks := tasks.push t
    let mut okCount : Nat := 0
    for t in tasks do
      match t.get with
      | .error e => throw (IO.userError s!"M2.5 task error: {e}")
      | .ok cqe =>
        if !cqe.isOk then throw (IO.userError s!"M2.5 NOP CQE failed: {cqe.res}")
        okCount := okCount + 1
    if okCount != 50 then
      throw (IO.userError s!"M2.5 expected 50 completions, got {okCount}")
    IO.println s!"[PASS] M2.5 AsyncRing IO.Promise/Task + eventfd bridge ({okCount} concurrent tasks)"
  finally
    ar.shutdown

/-- M5.1: Ring-native `IORING_OP_OPENAT` async open + write + read + close (zero POSIX `open()`). -/
def testM5AsyncOpenat : IO Unit := do
  let path := "/tmp/lean_uring_m5_openat.bin"
  let msg := "post-POSIX IORING_OP_OPENAT verified!".toUTF8
  let readBack ← Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 4096) do
    Switch.run fun sw => do
      let fw ← File.openWriteAsync sw path
      fw.writeAt msg 0
      fw.close
      let fr ← File.openReadAsync sw path
      fr.readAt msg.size.toUInt32 0
  if readBack != msg then
    throw (IO.userError "M5.1 openat round-trip mismatch!")
  IO.println s!"[PASS] M5.1 Linux IORING_OP_OPENAT async open/write/read/close ({msg.size} bytes)"

/-- M5.2: `IORING_REGISTER_FILES` + `IOSQE_FIXED_FILE` direct descriptor I/O. -/
def testM5FixedFiles : IO Unit := do
  let path := "/tmp/lean_uring_m5_fixed_fd.bin"
  let msg := "IOSQE_FIXED_FILE direct descriptor write+read!".toUTF8
  let fd ← Posix.openFile path (Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc)
  let ring ← LinuxRing.openRing 16
  ring.registerFiles #[fd]
  let pool0 ← RegionPool.create 2 4096
  let some (wSlot, pool1) := pool0.alloc | throw (IO.userError "alloc wSlot")
  let some (rSlot, pool2) := pool1.alloc | throw (IO.userError "alloc rSlot")
  let _ ← expectOk "writeBytes fixed fd" (← pool2.writeBytes wSlot msg)
  let wAddr ← pool2.slotAddr wSlot
  let rAddr ← pool2.slotAddr rSlot

  let poolDone ← (show LinuxM RegionPool from do
    let mut pool := pool2
    let mut eng ← CoreEngine.init (α := String)
    -- Fixed file index 0 with IOSQE_FIXED_FILE (not raw OS fd!)
    let (wTok, eng1) ← expectOk "fixed write"
      (← eng.submitOp (.write 0 wAddr msg.size.toUInt32 0) "w" (some wSlot) SqeFlags.fixedFile)
    pool ← expectOk "inFlight w" (pool.markInFlight wSlot wTok)
    let (wComps, eng2) ← drainUntil eng1 1
    if wComps[0]!.cqe.res.toInt != msg.size then
      throw (IO.userError s!"fixed file write returned {wComps[0]!.cqe.res}")
    pool ← expectOk "reclaim w" (pool.reclaimFromKernel wSlot wTok)

    let (rTok, eng3) ← expectOk "fixed read"
      (← eng2.submitOp (.read 0 rAddr msg.size.toUInt32 0) "r" (some rSlot) SqeFlags.fixedFile)
    pool ← expectOk "inFlight r" (pool.markInFlight rSlot rTok)
    let (rComps, _) ← drainUntil eng3 1
    if rComps[0]!.cqe.res.toInt != msg.size then
      throw (IO.userError s!"fixed file read returned {rComps[0]!.cqe.res}")
    pool ← expectOk "reclaim r" (pool.reclaimFromKernel rSlot rTok)
    let got ← expectOk "readBytes fixed fd" (← pool.readBytes rSlot msg.size.toUInt32)
    if got != msg then throw (IO.userError "M5.2 fixed file content mismatch!")
    return pool
  ).run ring

  let pool3 ← expectOk "rel w" (poolDone.release wSlot)
  let pool4 ← expectOk "rel r" (pool3.release rSlot)
  pool4.destroy
  ring.unregisterFiles
  ring.close
  Posix.closeFd fd
  IO.println s!"[PASS] M5.2 Linux IORING_REGISTER_FILES + IOSQE_FIXED_FILE ({msg.size} bytes verified)"

/-- M5.3: Native `IORING_OP_TIMEOUT` sleep (`UringM.sleepMs`). -/
def testM5TimeoutSleep : IO Unit := do
  let t0 ← IO.monoNanosNow
  Reactor.run (entries := 16) (bufferSlots := 4) (bufferSize := 1024) do
    UringM.sleepMs 25
  let t1 ← IO.monoNanosNow
  let elapsedMs := (t1 - t0) / 1000000
  if elapsedMs < 20 then
    throw (IO.userError s!"M5.3 sleepMs 25 returned too early ({elapsedMs} ms)")
  IO.println s!"[PASS] M5.3 Linux IORING_OP_TIMEOUT sleep (requested=25ms, elapsed={elapsedMs}ms)"

/-- M5.4: Linked SQEs (`IOSQE_IO_LINK` + `IORING_OP_LINK_TIMEOUT`) canceling a blocked pipe read. -/
def testM5LinkedTimeout : IO Unit := do
  let (rfd, wfd) ← Posix.pipe
  let (opCqe, tsCqe) ← Reactor.run (entries := 16) (bufferSlots := 4) (bufferSize := 1024) do
    UringM.withSlot fun slot => do
      let r ← UringM.getReactor
      let addr ← r.slotAddr slot
      let pair ← UringM.submitWithTimeout (.read rfd addr 64 0) (some slot) 20
      let _ ← UringM.submitOp (.close rfd)
      let _ ← UringM.submitOp (.close wfd)
      return pair
  if opCqe.errno? != some Errno.ecanceled then
    throw (IO.userError s!"M5.4 expected -ECANCELED for linked read, got res={opCqe.res}")
  IO.println s!"[PASS] M5.4 Linux IOSQE_IO_LINK + IORING_OP_LINK_TIMEOUT (read=-ECANCELED, timeout_res={tsCqe.res})"

/-- M6.1: Single `IORING_ACCEPT_MULTISHOT` SQE accepting 8 concurrent TCP connections. -/
def testM6MultishotAccept : IO Unit := do
  let nClients : Nat := 8
  let doneRef ← IO.mkRef (0 : Nat)
  Reactor.run (entries := 64) (bufferSlots := 16) (bufferSize := 1024) do
    Switch.run fun sw => do
      let listener ← Listener.bindLoopback sw 0 64
      -- Arm ONE single multishot accept SQE for all 8 connections
      sw.fork do
        listener.acceptMultishot sw nClients fun conn => do
          let req ← conn.recv 512
          if req.size > 0 then conn.sendAll req
          conn.close
      for i in [:nClients] do
        sw.fork do
          Switch.run fun csw => do
            let sock ← Socket.connectLoopback csw listener.port
            let msg := s!"multishot-client-{i}".toUTF8
            sock.sendAll msg
            let reply ← sock.recv 512
            if reply != msg then
              throw (IO.userError s!"M6.1 multishot echo mismatch on client {i}")
            doneRef.modify (· + 1)
      UringM.yield
  let got ← doneRef.get
  if got != nClients then
    throw (IO.userError s!"M6.1 expected {nClients} multishot echoes, got {got}")
  IO.println s!"[PASS] M6.1 Linux IORING_ACCEPT_MULTISHOT + IORING_CQE_F_MORE ({got} conns from 1 SQE)"

/-- M6.2: Provided Buffer Ring (`IORING_REGISTER_PBUF_RING` + `IOSQE_BUFFER_SELECT`) across wrap-around. -/
def testM6ProvidedBufRing : IO Unit := do
  let rounds : Nat := 24 -- exceeds 8-entry BufferRing (3× ring wrap-around + recycle!)
  Reactor.run (entries := 32) (bufferSlots := 4) (bufferSize := 1024) do
    Switch.run fun sw => do
      let br ← BufferRing.create sw 8 512 7
      let listener ← Listener.bindLoopback sw 0 16
      let srvSockRef : IO.Ref (Option Socket) ← IO.mkRef none
      sw.fork do
        let s ← listener.accept sw
        srvSockRef.set (some s)
        for i in [:rounds] do
          let got ← br.recvFrom s
          let expected := s!"pbuf-ring-round-{i}".toUTF8
          if got != expected then
            throw (IO.userError s!"M6.2 round {i} mismatch")
          s.sendAll got
        s.close
      let cli ← Socket.connectLoopback sw listener.port
      for i in [:rounds] do
        let msg := s!"pbuf-ring-round-{i}".toUTF8
        cli.sendAll msg
        let reply ← cli.recv 512
        if reply != msg then
          throw (IO.userError s!"M6.2 client round {i} mismatch")
      cli.close
  IO.println s!"[PASS] M6.2 Linux IORING_REGISTER_PBUF_RING + IOSQE_BUFFER_SELECT ({rounds} rounds, 3x wrap-around)"

/-- M6.3: `IORING_SETUP_SQPOLL` kernel-polled submission queue (zero-syscall submit path). -/
def testM6Sqpoll : IO Unit := do
  let count ← Reactor.run (entries := 32) (bufferSlots := 2) (bufferSize := 1024)
      (setupFlags := SetupFlags.sqpoll) do
    let mut ok : Nat := 0
    for _ in [:200] do
      let cqe ← UringM.submitOp .nop
      if !cqe.isOk then throw (IO.userError s!"M6.3 SQPOLL NOP failed: {cqe.res}")
      ok := ok + 1
    return ok
  if count != 200 then
    throw (IO.userError s!"M6.3 expected 200 SQPOLL NOPs, got {count}")
  IO.println s!"[PASS] M6.3 Linux IORING_SETUP_SQPOLL ({count} kernel-polled NOPs)"

/-- M11.1: Upstream Lean `Std.Async` (`Async` + `Selectable.one`) interoperability over `AsyncRing`. -/
def testM11StdAsyncAdapter : IO Unit := do
  let ar ← AsyncRing.start 64
  try
    -- 1. Concurrent Std.Async.Async ops over io_uring
    let act : Std.Async.Async (Nat × Bool) := do
      let ops : Array (Std.Async.Async Int32) :=
        (Array.range 40).map fun _ => ar.submitCheckedAsync .nop
      let results ← Std.Async.Async.concurrentlyAll ops
      let okCount := results.foldl (fun acc r => if r == 0 then acc + 1 else acc) 0
      -- 2. Race io_uring Selector against a libuv Std.Async.Sleep timer via Selectable.one
      let sel ← ar.selector .nop
      let timer ← Std.Async.Sleep.mk (Std.Time.Millisecond.Offset.ofInt 500)
      let wonUring ← Std.Async.Selectable.one #[
        Std.Async.Selectable.case sel (fun cqe => pure cqe.isOk),
        Std.Async.Selectable.case timer.selector (fun _ => pure false)
      ]
      return (okCount, wonUring)
    let (okCount, wonUring) ← act.block
    if okCount != 40 || !wonUring then
      throw (IO.userError s!"M11.1 Std.Async adapter failed: okCount={okCount}, wonUring={wonUring}")
    IO.println s!"[PASS] M11.1 Std.Async adapter (40 concurrentlyAll ops + Selectable.one vs libuv timer)"
  finally
    ar.shutdown

/-- M12.1: Multishot `IORING_RECV_MULTISHOT` + `BufferRing` streaming 16 messages from 1 SQE. -/
def testM12MultishotRecv : IO Unit := do
  let rounds : Nat := 16
  let gotRef ← IO.mkRef (0 : Nat)
  Reactor.run (entries := 64) (bufferSlots := 8) (bufferSize := 1024) do
    Switch.run fun sw => do
      let br ← BufferRing.create sw 8 512 9
      let listener ← Listener.bindLoopback sw 0 16
      sw.fork do
        let s ← listener.accept sw
        br.recvMultishot s fun chunk => do
          gotRef.modify (· + chunk.size)
          s.sendAll chunk
        s.close
      let cli ← Socket.connectLoopback sw listener.port
      let mut sentTotal : Nat := 0
      for i in [:rounds] do
        let msg := s!"mrecv-msg-{i}|".toUTF8
        sentTotal := sentTotal + msg.size
        cli.sendAll msg
        let reply ← cli.recv 512
        if reply != msg then
          throw (IO.userError s!"M12.1 round {i} echo mismatch")
      cli.close
      UringM.yield
  let got ← gotRef.get
  if got == 0 then
    throw (IO.userError "M12.1 expected non-zero bytes received via multishot recv")
  IO.println s!"[PASS] M12.1 Linux IORING_RECV_MULTISHOT + BufferRing ({rounds} msgs, {got} bytes from 1 SQE)"

/-- M12.2: Direct descriptors (`IORING_FILE_INDEX_ALLOC` on `openatDirect` + `IOSQE_FIXED_FILE` + `closeDirect`). -/
def testM12DirectDescriptors : IO Unit := do
  let path := "/tmp/lean_uring_m12_direct.bin"
  let msg := "Direct descriptor I/O bypassing the Linux fd table!".toUTF8
  let ring ← LinuxRing.openRing 16
  -- Register an empty sparse table of 4 direct descriptor slots and enable kernel auto-allocation
  ring.registerFiles (Array.replicate 4 (-1 : Int32))
  ring.registerFileAllocRange 0 4
  let mut pool ← RegionPool.create 4 4096
  let some (pSlot, pool1) := pool.alloc | throw (IO.userError "alloc pSlot")
  let some (wSlot, pool2) := pool1.alloc | throw (IO.userError "alloc wSlot")
  let some (rSlot, pool3) := pool2.alloc | throw (IO.userError "alloc rSlot")
  pool := pool3
  let _ ← expectOk "write path" (← pool.writeBytes pSlot (path.toUTF8.push 0))
  let _ ← expectOk "write msg" (← pool.writeBytes wSlot msg)
  let pAddr ← pool.slotAddr pSlot
  let wAddr ← pool.slotAddr wSlot
  let rAddr ← pool.slotAddr rSlot
  let flags ← Posix.nativeOpenFlags
    (Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc ||| Posix.OpenFlags.noCloexec)
  let readBack ← LinuxM.exec ring do
    let mut eng ← CoreEngine.init (α := String)
    -- Open directly into the registered file table (no process fd allocated!)
    let (_, eng1) ← expectOk "openatDirect"
      (← eng.submitOp (.openatDirect atFdcwd pAddr flags 0o644 fileIndexAlloc) "openDirect")
    let (openComps, eng2) ← drainUntil eng1 1
    let directSlot := openComps[0]!.cqe.res
    if directSlot < 0 then
      throw (IO.userError s!"M12.2 openatDirect failed: res={directSlot}")
    -- Write and read using IOSQE_FIXED_FILE on the kernel-allocated direct slot
    let (_, eng3) ← expectOk "direct write"
      (← eng2.submitOp (.write directSlot wAddr msg.size.toUInt32 0) "w" (some wSlot) SqeFlags.fixedFile)
    let (wComps, eng4) ← drainUntil eng3 1
    if wComps[0]!.cqe.res != Int32.ofInt msg.size then
      throw (IO.userError s!"M12.2 direct write failed: res={wComps[0]!.cqe.res}")
    let (_, eng5) ← expectOk "direct read"
      (← eng4.submitOp (.read directSlot rAddr msg.size.toUInt32 0) "r" (some rSlot) SqeFlags.fixedFile)
    let (rComps, eng6) ← drainUntil eng5 1
    if rComps[0]!.cqe.res != Int32.ofInt msg.size then
      throw (IO.userError s!"M12.2 direct read failed: res={rComps[0]!.cqe.res}")
    -- Close the direct descriptor slot itself via closeDirect
    let (_, eng7) ← expectOk "closeDirect"
      (← eng6.submitOp (.closeDirect directSlot.toUInt32) "closeDirect")
    let (cComps, _) ← drainUntil eng7 1
    if cComps[0]!.cqe.res != 0 then
      throw (IO.userError s!"M12.2 closeDirect failed: res={cComps[0]!.cqe.res}")
    let bytes ← expectOk "read back" (← pool.readBytes rSlot msg.size.toUInt32)
    return (directSlot, bytes)
  if readBack.2 != msg then
    throw (IO.userError "M12.2 direct descriptor read-back mismatch")
  let pool4 ← expectOk "rel p" (pool.release pSlot)
  let pool5 ← expectOk "rel w" (pool4.release wSlot)
  let pool6 ← expectOk "rel r" (pool5.release rSlot)
  pool6.destroy
  ring.unregisterFiles
  ring.close
  IO.println s!"[PASS] M12.2 Linux direct descriptors IORING_FILE_INDEX_ALLOC (slot={readBack.1}, {msg.size} bytes)"

/-- M12.3: Zero-copy `IORING_OP_SEND_ZC` with `IORING_CQE_F_NOTIF` pinned-slot drain. -/
def testM12SendZeroCopy : IO Unit := do
  let payload := ByteArray.mk (Array.replicate 8192 (0x5A : UInt8))
  let echoed ← Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 16384) do
    Switch.run fun sw => do
      let listener ← Listener.bindLoopback sw 0 16
      sw.fork do
        let s ← listener.accept sw
        let mut received : Nat := 0
        while received < payload.size do
          let chunk ← s.recv 4096
          if chunk.isEmpty then break
          received := received + chunk.size
        s.sendAll (s!"{received}".toUTF8)
        s.close
      let cli ← Socket.connectLoopback sw listener.port
      UringM.withSlot fun slot => do
        let r ← UringM.getReactor
        r.writeSlotBytes slot payload 0
        cli.sendZeroCopySlotAll slot payload.size.toUInt32
      let reply ← cli.recv 64
      cli.close
      return String.fromUTF8! reply
  if echoed != s!"{payload.size}" then
    throw (IO.userError s!"M12.3 SEND_ZC byte count mismatch: got {echoed}, expected {payload.size}")
  IO.println s!"[PASS] M12.3 Linux IORING_OP_SEND_ZC + IORING_CQE_F_NOTIF ({payload.size} bytes verified)"

/-- M12.4: Kernel-to-kernel zero-copy `IORING_OP_SPLICE` (pipe → file). -/
def testM12Splice : IO Unit := do
  let path := "/tmp/lean_uring_m12_splice.bin"
  let msg := "Zero-copy kernel-to-kernel IORING_OP_SPLICE transfer!".toUTF8
  let (rfd, wfd) ← Posix.pipe
  let outFd ← Posix.openFile path (Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.trunc)
  let readBack ← Reactor.run (entries := 32) (bufferSlots := 4) (bufferSize := 4096) do
    UringM.withSlot fun slot => do
      let r ← UringM.getReactor
      r.writeSlotBytes slot msg 0
      let addr ← r.slotAddr slot
      -- Write into pipe, splice directly from pipe into file at offset 0 (offIn = -1 for pipe!)
      let _ ← UringM.submitChecked (.write wfd addr msg.size.toUInt32 0) (some slot)
      let spliced ← UringM.submitChecked (.splice rfd (UInt64.ofInt (-1)) outFd 0 msg.size.toUInt32 0) none
      if spliced != Int32.ofInt msg.size then
        throw (IO.userError s!"M12.4 splice short transfer: {spliced}")
      let _ ← UringM.submitChecked (.read outFd addr msg.size.toUInt32 0) (some slot)
      let got ← r.readSlotBytes slot msg.size.toUInt32
      let _ ← UringM.submitOp (.close rfd)
      let _ ← UringM.submitOp (.close wfd)
      let _ ← UringM.submitOp (.close outFd)
      return got
  if readBack != msg then
    throw (IO.userError "M12.4 splice verification mismatch")
  IO.println s!"[PASS] M12.4 Linux IORING_OP_SPLICE pipe → file ({msg.size} bytes zero-copy verified)"

/-- M12.5: Post-POSIX async filesystem ops (`mkdirat`, `fsync`, `statx`, `renameat`, `unlinkat`, `rmdir`). -/
def testM12FilesystemOps : IO Unit := do
  let dir := "/tmp/lean_uring_m12_fsdir"
  let f1 := s!"{dir}/a.txt"
  let f2 := s!"{dir}/b.txt"
  let msg := "Post-POSIX async statx + fsync + renameat + unlinkat!".toUTF8
  -- Best-effort cleanup from any prior interrupted run
  try IO.FS.removeFile f1 catch _ => pure ()
  try IO.FS.removeFile f2 catch _ => pure ()
  try IO.FS.removeDir dir catch _ => pure ()
  let sz ← Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 4096) do
    FS.mkdir dir
    Switch.run fun sw => do
      let f ← File.openWriteAsync sw f1
      f.writeAt msg 0
      f.fsync
      f.close
    let stxSize ← FS.statxSize f1
    FS.rename f1 f2
    let stxSize2 ← FS.statxSize f2
    if stxSize != stxSize2 then
      throw (IO.userError s!"M12.5 statx size changed across rename: {stxSize} vs {stxSize2}")
    FS.unlink f2
    FS.rmdir dir
    return stxSize2
  if sz != UInt64.ofNat msg.size then
    throw (IO.userError s!"M12.5 statx size mismatch: got {sz}, expected {msg.size}")
  IO.println s!"[PASS] M12.5 Linux async FS ops (mkdirat/fsync/statx={sz}B/renameat/unlinkat/rmdir)"

/-- R1: `SQPOLL` backpressure when concurrent fibers overflow a small SQ inside `submitCoreOp`. -/
def testRegSqpollBackpressure : IO Unit := do
  let nFibers : Nat := 64
  let doneRef ← IO.mkRef (0 : Nat)
  Reactor.run (entries := 8) (bufferSlots := 2) (bufferSize := 512)
      (setupFlags := SetupFlags.sqpoll) do
    Switch.run fun sw => do
      for _ in [:nFibers] do
        sw.fork do
          let cqe ← sw.submitOp .nop
          if !cqe.isOk then
            throw (IO.userError s!"R1 SQPOLL backpressure NOP failed: res={cqe.res}")
          doneRef.modify (· + 1)
      UringM.yield
  let got ← doneRef.get
  if got != nFibers then
    throw (IO.userError s!"R1 expected {nFibers} SQPOLL backpressure completions, got {got}")
  IO.println s!"[PASS] R1 SQPOLL backpressure flush propagation ({got} fibers on 8-entry SQPOLL ring)"

/-- R2: `Switch` cancels unbounded `acceptMultishot` and `recvMultishot` cleanly on sibling error. -/
def testRegSwitchCancelMultishot : IO Unit := do
  let caughtAccept ← Reactor.run (entries := 32) (bufferSlots := 4) (bufferSize := 1024) do
    try
      Switch.run fun sw => do
        let listener ← Listener.bindLoopback sw 0 16
        sw.fork do
          listener.acceptMultishot sw 0 fun conn => do
            let _ ← conn.recv 64
            conn.close
        UringM.sleepMs 15
        throw (IO.userError "r2-accept-sibling-fail")
      return false
    catch e =>
      return toString e == "r2-accept-sibling-fail"
  if !caughtAccept then
    throw (IO.userError "R2 failed to cancel unbounded acceptMultishot on Switch error")

  let caughtRecv ← Reactor.run (entries := 32) (bufferSlots := 4) (bufferSize := 1024) do
    try
      Switch.run fun sw => do
        let br ← BufferRing.create sw 8 256 11
        let listener ← Listener.bindLoopback sw 0 16
        let connectedRef ← IO.mkRef false
        sw.fork do
          let srv ← listener.accept sw
          connectedRef.set true
          br.recvMultishot srv fun _ => pure ()
        let _cli ← Socket.connectLoopback sw listener.port
        UringM.sleepMs 15
        throw (IO.userError "r2-recv-sibling-fail")
      return false
    catch e =>
      return toString e == "r2-recv-sibling-fail"
  if !caughtRecv then
    throw (IO.userError "R2 failed to cancel recvMultishot on Switch error")
  IO.println "[PASS] R2 Switch cancellation unwinds unbounded acceptMultishot & recvMultishot cleanly"

/-- R3: Stale-handle guard on closed `File`/`Socket`/`Listener` and post-close `RawRing` safety. -/
def testRegClosedHandleGuard : IO Unit := do
  let path := "/tmp/lean_uring_r3_closed.bin"
  IO.FS.writeBinFile path "hello".toUTF8
  Reactor.run (entries := 16) (bufferSlots := 2) (bufferSize := 512) do
    Switch.run fun sw => do
      let f ← File.openRead sw path
      f.close
      let fileRejected ← try
        let _ ← f.readAt 5 0
        pure false
      catch _ => pure true
      if !fileRejected then
        throw (IO.userError "R3 expected closed File.readAt to throw")

      let listener ← Listener.bindLoopback sw 0 8
      let cli ← Socket.connectLoopback sw listener.port
      let srv ← listener.accept sw
      cli.close
      let sockRejected ← try
        let _ ← cli.recv 16
        pure false
      catch _ => pure true
      if !sockRejected then
        throw (IO.userError "R3 expected closed Socket.recv to throw")
      srv.close
      listener.close
      let listenerRejected ← try
        let _ ← listener.accept sw
        pure false
      catch _ => pure true
      if !listenerRejected then
        throw (IO.userError "R3 expected closed Listener.accept to throw")
  -- Verify post-close RawRing access returns safe defaults instead of SIGSEGV
  let ring ← LinuxRing.openRing 8
  ring.close
  let _ ← RawRing.loadSqHeadAcquire ring.raw
  let _ ← RawRing.loadSqFlagsAcquire ring.raw
  let _ ← RawRing.loadCqTailAcquire ring.raw
  let _ ← RawRing.cqeUserData ring.raw 0
  IO.println "[PASS] R3 Closed File/Socket/Listener guards & post-close RawRing safety"

/-- R4: Concurrent two-slot `FS.statxSize` / `FS.rename` on a 2-slot pool (no deadlock, both slots pinned). -/
def testRegTwoSlotSmallPool : IO Unit := do
  let dir := "/tmp/lean_uring_r4_twoslot"
  try IO.FS.createDirAll dir catch _ => pure ()
  let mut paths : Array String := #[]
  for i in [:6] do
    let p := s!"{dir}/f{i}.bin"
    IO.FS.writeBinFile p (ByteArray.mk (Array.replicate (100 + i) 0x42))
    paths := paths.push p
  let totalRef ← IO.mkRef (0 : UInt64)
  -- Only 2 slots total across 6 concurrent fibers: nested `withSlot` would deadlock here!
  Reactor.run (entries := 32) (bufferSlots := 2) (bufferSize := 512) do
    Switch.run fun sw => do
      for p in paths do
        sw.fork do
          let sz ← FS.statxSize p
          totalRef.modify (· + sz)
      UringM.yield
  for p in paths do
    try IO.FS.removeFile p catch _ => pure ()
  try IO.FS.removeDir dir catch _ => pure ()
  let total ← totalRef.get
  -- 100 + 101 + 102 + 103 + 104 + 105 = 615
  if total != 615 then
    throw (IO.userError s!"R4 expected total size 615, got {total}")
  IO.println s!"[PASS] R4 Atomic two-slot FS.statxSize on 2-slot pool (6 concurrent fibers, total={total}B)"

/-- R5: `AsyncRing` CQ admission backpressure (> cqCap concurrent ops) & `Selector` kernel cancel. -/
def testRegAsyncRingBackpressureAndSelectCancel : IO Unit := do
  let ar ← AsyncRing.start 16 -- cqCap = 32, submit 128 concurrent ops!
  let (rfd, wfd) ← Posix.pipe
  let mut bufPool ← RegionPool.create 1 64
  let some (slot, bufPool1) := bufPool.alloc | throw (IO.userError "R5 alloc slot")
  bufPool := bufPool1
  let bufAddr ← bufPool.slotAddr slot
  try
    let act : Std.Async.Async (Nat × Bool) := do
      let ops : Array (Std.Async.Async Int32) :=
        (Array.range 128).map fun _ => ar.submitCheckedAsync .nop
      let results ← Std.Async.Async.concurrentlyAll ops
      let okCount := results.foldl (fun acc r => if r == 0 then acc + 1 else acc) 0
      -- Race a blocking empty-pipe read against a 20ms timer; timer wins and cancels the pipe read
      let readSel ← ar.selector (.read rfd bufAddr 64 0)
      let timer ← Std.Async.Sleep.mk (Std.Time.Millisecond.Offset.ofInt 20)
      let timerWon ← Std.Async.Selectable.one #[
        Std.Async.Selectable.case readSel (fun _ => pure false),
        Std.Async.Selectable.case timer.selector (fun _ => pure true)
      ]
      return (okCount, timerWon)
    let (okCount, timerWon) ← act.block
    if okCount != 128 || !timerWon then
      throw (IO.userError s!"R5 failed: okCount={okCount}, timerWon={timerWon}")
    IO.println "[PASS] R5 AsyncRing 128-op backpressure (entries=16) + Selectable.one IORING_OP_ASYNC_CANCEL"
  finally
    -- Shutdown must return promptly (not hang!) because unregisterFn cancelled the pipe read
    ar.shutdown
    if let .ok p' := bufPool.release slot then
      p'.destroy
    try Posix.closeFd rfd catch _ => pure ()
    try Posix.closeFd wfd catch _ => pure ()

/-- R6: `BufferRing.recvMultishot` serializes callbacks (shared `withSlot` safe) & isolates per-client errors. -/
def testRegMultishotSerializationAndIsolation : IO Unit := do
  let client1CaughtRef ← IO.mkRef false
  let client2EchoBytesRef ← IO.mkRef (0 : Nat)
  Reactor.run (entries := 64) (bufferSlots := 8) (bufferSize := 1024) do
    Switch.run fun sw => do
      let br ← BufferRing.create sw 16 256 12
      let listener ← Listener.bindLoopback sw 0 16
      -- Server accepts 2 clients on the shared server `Switch` & `BufferRing`
      sw.fork do
        let s1 ← listener.accept sw
        sw.fork do
          try
            br.recvMultishot s1 fun _ => do
              throw (IO.userError "r6-client1-callback-error")
          catch e =>
            if toString e == "r6-client1-callback-error" then
              client1CaughtRef.set true
          s1.close
        let s2 ← listener.accept sw
        sw.fork do
          -- Reuses ONE shared slot across all pipelined chunks; must not race or close early!
          UringM.withSlot fun slot => do
            let r ← UringM.getReactor
            br.recvMultishot s2 fun chunk => do
              r.writeSlotBytes slot chunk 0
              s2.sendSlotAll slot chunk.size.toUInt32
          s2.close
      -- Client 1 triggers an isolated error on server handler 1
      let c1 ← Socket.connectLoopback sw listener.port
      c1.sendAll "boom".toUTF8
      -- Client 2 connects AFTER Client 1 and pipelines 4 rapid chunks; server Switch must still be healthy!
      let c2 ← Socket.connectLoopback sw listener.port
      let payload := "chunk-0123456789|".toUTF8
      for _ in [:4] do
        c2.sendAll payload
      let mut got : Nat := 0
      while got < payload.size * 4 do
        let reply ← c2.recv 512
        if reply.isEmpty then break
        got := got + reply.size
      client2EchoBytesRef.set got
      c2.close
      c1.close
  let c1Caught ← client1CaughtRef.get
  let c2Bytes ← client2EchoBytesRef.get
  if !c1Caught || c2Bytes != 68 then
    throw (IO.userError s!"R6 failed: c1Caught={c1Caught}, c2Bytes={c2Bytes} (expected 68)")
  IO.println s!"[PASS] R6 BufferRing.recvMultishot callback serialization & per-client error isolation ({c2Bytes}B)"

/-- R7: `AsyncRing.start 1` clamps ring entries safely so wakeup + cancel slots never livelock. -/
def testRegAsyncRingMinEntries : IO Unit := do
  let ar ← AsyncRing.start 1
  try
    let act : Std.Async.Async Nat := do
      let ops : Array (Std.Async.Async Int32) :=
        (Array.range 32).map fun _ => ar.submitCheckedAsync .nop
      let results ← Std.Async.Async.concurrentlyAll ops
      return results.foldl (fun acc r => if r == 0 then acc + 1 else acc) 0
    let okCount ← act.block
    if okCount != 32 then
      throw (IO.userError s!"R7 expected 32 completions on AsyncRing.start 1, got {okCount}")
    IO.println "[PASS] R7 AsyncRing.start 1 minimum-entry clamp (32 concurrent ops, no livelock)"
  finally
    ar.shutdown

/-- R8: `Switch.sleepMs 60000` & atomic 2-slot `Switch.submitWithTimeout` cancel promptly on sibling error. -/
def testRegSwitchSleepAndTimeoutCancel : IO Unit := do
  let (rfd, wfd) ← Posix.pipe
  let t0 ← IO.monoMsNow
  let caught ← Reactor.run (entries := 32) (bufferSlots := 4) (bufferSize := 512) do
    try
      Switch.run fun sw => do
        sw.onRelease (do
          let _ ← UringM.submitOp (.close rfd)
          let _ ← UringM.submitOp (.close wfd)
          pure ())
        sw.fork do
          sw.sleepMs 60000
        sw.fork do
          let _ ← sw.submitWithTimeout (fun _ addr => .read rfd addr 64 0) 60000
          pure ()
        sw.sleepMs 15
        throw (IO.userError "r8-cancel-sleep")
      return false
    catch e =>
      return toString e == "r8-cancel-sleep"
  let elapsed := (← IO.monoMsNow) - t0
  if !caught || elapsed ≥ 2000 then
    throw (IO.userError s!"R8 failed: caught={caught}, elapsed={elapsed}ms")
  IO.println s!"[PASS] R8 Switch.sleepMs(60s) & Switch.submitWithTimeout cancelled in {elapsed}ms"

/-- R9: `File.readAt` chunks transparently when `len > slotSize` (no silent truncation). -/
def testRegFileReadAtChunking : IO Unit := do
  let path := "/tmp/lean_uring_r9_readat.bin"
  let totalBytes : Nat := 100 * 1024
  let payload := ByteArray.mk <| (Array.range totalBytes).map fun i => UInt8.ofNat ((i * 7 + 13) % 251)
  IO.FS.writeBinFile path payload
  let readBack ← Reactor.run (entries := 32) (bufferSlots := 2) (bufferSize := 4096) do
    Switch.run fun sw => do
      let f ← File.openReadAsync sw path
      f.readAt totalBytes.toUInt32 0
  try IO.FS.removeFile path catch _ => pure ()
  if readBack != payload then
    throw (IO.userError s!"R9 File.readAt mismatch: got {readBack.size}B, expected {payload.size}B")
  IO.println s!"[PASS] R9 File.readAt multi-slot chunking ({readBack.size}B over 4KiB slots)"

/-- R10: Safe buffer-owning `AsyncRing` (`writeAsync`/`readAsync`/`sleepAsync`/`readSelector`/`sleepSelector`). -/
def testRegAsyncRingManagedBuffers : IO Unit := do
  let ar ← AsyncRing.start (entries := 32) (bufferSlots := 4) (bufferSize := 4096)
  let (rfd, wfd) ← Posix.pipe
  let msg := "Zero-raw-pointer managed AsyncRing DMA transfer!".toUTF8
  try
    let act : Std.Async.Async (ByteArray × Bool) := do
      let nWritten ← ar.writeAsync wfd msg
      if nWritten != msg.size then
        throw (IO.userError s!"R10 short write: {nWritten}")
      let got ← ar.readAsync rfd 256
      ar.sleepAsync 10
      -- Race a blocking managed readSelector (empty pipe) against a managed sleepSelector
      let readSel ← ar.readSelector rfd 64
      let sleepSel ← ar.sleepSelector 20
      let sleepWon ← Std.Async.Selectable.one #[
        Std.Async.Selectable.case readSel (fun _ => pure false),
        Std.Async.Selectable.case sleepSel (fun _ => pure true)
      ]
      return (got, sleepWon)
    let (got, sleepWon) ← act.block
    if got != msg || !sleepWon then
      throw (IO.userError s!"R10 failed: got={got.size}B, sleepWon={sleepWon}")
    IO.println s!"[PASS] R10 Managed AsyncRing readAsync/writeAsync/sleepAsync + readSelector cancel ({got.size}B)"
  finally
    ar.shutdown
    try Posix.closeFd rfd catch _ => pure ()
    try Posix.closeFd wfd catch _ => pure ()

/-- R11: Structured `UringError.isErrno` matching (`ENOENT` and `ECANCELED`). -/
def testRegStructuredErrno : IO Unit := do
  let (gotEnoent, gotEcanceled) ← Reactor.run (entries := 16) (bufferSlots := 2) (bufferSize := 512) do
    let enoentOk ←
      try
        Switch.run fun sw => do
          let _ ← File.openReadAsync sw "/tmp/definitely_missing_lean_uring_r11_xyz.bin"
          pure false
      catch e =>
        pure (UringError.isErrno e Errno.enoent)
    let ecanceledRef ← IO.mkRef false
    let _ ←
      try
        Switch.run fun sw => do
          sw.fork do
            try
              sw.sleepMs 60000
            catch e =>
              if UringError.isErrno e Errno.ecanceled then
                ecanceledRef.set true
          sw.sleepMs 15
          throw (IO.userError "r11-trigger-cancel")
        pure ()
      catch _ => pure ()
    return (enoentOk, ← ecanceledRef.get)
  if !gotEnoent || !gotEcanceled then
    throw (IO.userError s!"R11 structured errno check failed: enoent={gotEnoent}, ecanceled={gotEcanceled}")
  IO.println "[PASS] R11 Structured UringError.isErrno matching (ENOENT & ECANCELED verified)"

/-- R12: IPv4 + IPv6 `Listener.bind` & async `Socket.connect` (`IORING_OP_CONNECT`) + async `File.size`. -/
def testRegIpv6ConnectAndAsyncSize : IO Unit := do
  let path := "/tmp/lean_uring_r12_size.bin"
  let payload := ByteArray.mk (Array.replicate 7777 0x33)
  IO.FS.writeBinFile path payload
  let (echoedV6, asyncSize) ← Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 1024) do
    Switch.run fun sw => do
      -- 1. IPv6 ::1 bind + async IORING_OP_CONNECT round-trip
      let listener ← Listener.bind sw "::1" 0 16
      sw.fork do
        let srv ← listener.accept sw
        let req ← srv.recv 256
        srv.sendAll req
        srv.close
      let cli ← Socket.connect sw "::1" listener.port
      let msg := "hello-ipv6-async-connect".toUTF8
      cli.sendAll msg
      let reply ← cli.recv 256
      cli.close
      -- 2. Async File.size via IORING_OP_STATX (AT_EMPTY_PATH)
      let f ← File.openReadAsync sw path
      let sz ← f.size
      return (reply == msg, sz)
  try IO.FS.removeFile path catch _ => pure ()
  if !echoedV6 || asyncSize != 7777 then
    throw (IO.userError s!"R12 failed: echoedV6={echoedV6}, asyncSize={asyncSize}")
  IO.println s!"[PASS] R12 IPv6 (::1) IORING_OP_CONNECT + async File.size ({asyncSize}B via AT_EMPTY_PATH)"

/-- R13: `BufferRing.recvMultishot` bounded TCP backpressure (`maxQueued := 2`) pause & re-arm. -/
def testRegMultishotBackpressure : IO Unit := do
  let chunks : Nat := 20
  let chunkMsg := "backpressure-pkt-0123456789|".toUTF8
  let expectedBytes := chunks * chunkMsg.size
  let receivedRef ← IO.mkRef (0 : Nat)
  Reactor.run (entries := 64) (bufferSlots := 8) (bufferSize := 1024) do
    Switch.run fun sw => do
      let br ← BufferRing.create sw 8 256 13
      let listener ← Listener.bind sw "127.0.0.1" 0 16
      sw.fork do
        let srv ← listener.accept sw
        -- Deliberately slow consumer + tiny `maxQueued := 2` forces cancel/pause & re-arm
        br.recvMultishot srv (maxQueued := 2) fun bs => do
          receivedRef.modify (· + bs.size)
          sw.sleepMs 2
        srv.close
      let cli ← Socket.connect sw "127.0.0.1" listener.port
      for _ in [:chunks] do
        cli.sendAll chunkMsg
      cli.close
  let got ← receivedRef.get
  if got != expectedBytes then
    throw (IO.userError s!"R13 backpressure byte mismatch: got {got}, expected {expectedBytes}")
  IO.println s!"[PASS] R13 Bounded multishot recv TCP backpressure (maxQueued=2, {got}B lossless)"

/-- R14: Runtime SPSC thread-affinity guard rejects cross-thread `Reactor` & `RawRing` access. -/
def testRegSpscThreadGuard : IO Unit := do
  -- 1. Cross-thread Reactor access caught by `Reactor.assertOwnerThread`
  let reactorCaught ← Reactor.run (entries := 16) (bufferSlots := 2) (bufferSize := 512) do
    let r ← UringM.getReactor
    let task ← IO.asTask (prio := .dedicated) do
      try
        r.assertOwnerThread
        return false
      catch e =>
        return (toString e).startsWith "SPSC violation"
    match task.get with
    | .ok ok => return ok
    | .error e => throw e
  -- 2. Cross-thread RawRing.enter caught by C shim `pthread_equal(r->owner_tid, pthread_self())`
  let ring ← LinuxRing.openRing 8
  let ringCaught ← do
    let task ← IO.asTask (prio := .dedicated) do
      try
        let _ ← RawRing.enter ring.raw 0 0 0
        return false
      catch e =>
        return (toString e).startsWith "SPSC violation"
    match task.get with
    | .ok ok => pure ok
    | .error e => throw e
  ring.close
  if !reactorCaught || !ringCaught then
    throw (IO.userError s!"R14 SPSC guard failed: reactor={reactorCaught}, ring={ringCaught}")
  IO.println "[PASS] R14 Runtime SPSC thread-affinity guard (Reactor & RawRing cross-thread rejected)"

/-- R15: `O_DIRECT` unaligned-size parallel copy (13,579B) + 1,000-fiber concurrent soak stress. -/
def testRegDirectUnalignedAndSoak : IO Unit := do
  -- 1. O_DIRECT unaligned copy (13,579 bytes — not a multiple of 4096!)
  let srcPath := "/var/tmp/lean_uring_r15_direct_src.bin"
  let dstPath := "/var/tmp/lean_uring_r15_direct_dst.bin"
  let payload := ByteArray.mk <| (Array.range 13579).map fun i => UInt8.ofNat ((i * 17 + 3) % 251)
  IO.FS.writeBinFile srcPath payload
  let directRan ←
    try
      let copied ← Reactor.run (entries := 32) (bufferSlots := 4) (bufferSize := 8192) do
        Switch.run fun sw => do
          let fSrc ← File.openReadAsync sw srcPath (direct := true)
          let fDst ← File.openWriteAsync sw dstPath (direct := true)
          Flow.copyFileParallel fSrc fDst (depth := 2) (direct := true)
      if copied.toNat != payload.size then
        throw (IO.userError s!"R15 O_DIRECT size mismatch: {copied} vs {payload.size}")
      let got ← IO.FS.readBinFile dstPath
      if got != payload then
        throw (IO.userError "R15 O_DIRECT content mismatch")
      pure true
    catch e =>
      -- Skip cleanly only if the host filesystem (e.g. tmpfs) rejects O_DIRECT with EINVAL
      if UringError.isErrno e Errno.einval then pure false else throw e
  try IO.FS.removeFile srcPath catch _ => pure ()
  try IO.FS.removeFile dstPath catch _ => pure ()

  -- 2. 1,000-fiber / 2,000-op high-concurrency soak on a 32-entry ring (heavy SQ/CQ wrap & backpressure)
  let soakCountRef ← IO.mkRef (0 : Nat)
  Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 1024) do
    Switch.run fun sw => do
      for _ in [:1000] do
        sw.fork do
          let _ ← sw.submitChecked .nop
          let _ ← sw.submitChecked .nop
          soakCountRef.modify (· + 2)
      UringM.yield
  let soakOps ← soakCountRef.get
  if soakOps != 2000 then
    throw (IO.userError s!"R15 soak expected 2000 ops, got {soakOps}")
  IO.println s!"[PASS] R15 O_DIRECT unaligned 13579B copy (supported={directRan}) + 1000-fiber/2000-op soak"

/-- R16: Daemon & networking helpers (`IORING_OP_SHUTDOWN` TCP half-close, `TCP_NODELAY`,
    `IORING_FSYNC_DATASYNC`, `MSG_NOSIGNAL`, `ignoreSigpipe`, `signalfdTermInt`). -/
def testRegDaemonNetworkingHelpers : IO Unit := do
  -- 1. TCP half-close (`Socket.shutdown ShutdownHow.wr`) + `Socket.setTcpNoDelay` + `MSG_NOSIGNAL`
  Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 4096) do
    Switch.run fun sw => do
      let listener ← Listener.bindLoopback sw 0
      let serverDone ← IO.mkRef false
      sw.fork do
        let srv ← listener.accept sw
        srv.setTcpNoDelay true
        let req ← srv.recv 64
        if String.fromUTF8! req != "half-close-req" then
          throw (IO.userError s!"R16 unexpected req: {String.fromUTF8! req}")
        -- Client half-closed write side via `IORING_OP_SHUTDOWN(SHUT_WR)`, so next recv must see EOF
        let eof ← srv.recv 64
        if eof.size != 0 then
          throw (IO.userError s!"R16 expected EOF after SHUT_WR, got {eof.size} bytes")
        -- Server can still write response over the half-open TCP stream!
        srv.sendAll "half-close-resp".toUTF8
        srv.close
        serverDone.set true
      let cli ← Socket.connectLoopback sw listener.port
      cli.setTcpNoDelay true
      cli.sendAll "half-close-req".toUTF8
      cli.shutdown ShutdownHow.wr
      let resp ← cli.recv 64
      if String.fromUTF8! resp != "half-close-resp" then
        throw (IO.userError s!"R16 unexpected resp: {String.fromUTF8! resp}")
      let eof2 ← cli.recv 64
      if eof2.size != 0 then
        throw (IO.userError s!"R16 expected server EOF, got {eof2.size} bytes")
      -- Sending onto a half-closed socket with `MSG_NOSIGNAL` must return an error cleanly (no SIGPIPE crash)
      let sendErr ←
        try
          cli.sendAll "after-shutdown".toUTF8
          pure false
        catch e =>
          pure (UringError.isErrno e Errno.epipe || UringError.isErrno e Errno.econnreset)
      if !sendErr then
        throw (IO.userError "R16 expected EPIPE/ECONNRESET on send after SHUT_WR")
      while !(← serverDone.get) do
        UringM.yield

  -- 2. `File.fdatasync` (`IORING_FSYNC_DATASYNC`)
  let syncPath := "/tmp/lean_uring_r16_datasync.bin"
  let syncPayload := "wal-frame-datasync".toUTF8
  Reactor.run (entries := 16) (bufferSlots := 4) (bufferSize := 4096) do
    Switch.run fun sw => do
      let f ← File.openWriteAsync sw syncPath
      f.writeAt syncPayload 0
      f.fdatasync
  let gotSync ← IO.FS.readBinFile syncPath
  try IO.FS.removeFile syncPath catch _ => pure ()
  if gotSync != syncPayload then
    throw (IO.userError "R16 File.fdatasync content mismatch")

  -- 3. `Posix.ignoreSigpipe` & `Posix.signalfdTermInt`
  Posix.ignoreSigpipe
  let sfd ← Posix.signalfdTermInt
  if sfd < 0 then
    throw (IO.userError s!"R16 signalfdTermInt returned invalid fd={sfd}")
  Posix.closeFd sfd
  IO.println "[PASS] R16 Daemon helpers (IORING_OP_SHUTDOWN half-close, TCP_NODELAY, fdatasync, MSG_NOSIGNAL, signalfd)"

/-- R17: Reusable `Uring.Daemon.LinuxWal` (linked + `O_DIRECT|O_DSYNC` + `fsyncAll` + `truncate`)
and `Uring.Daemon.LinuxReactor` (unified single-ring TCP echo + WAL on one `CoreEngine`). -/
def testRegDaemonWalAndReactor : IO Unit := do
  -- 1. `Uring.Daemon.LinuxWal` with 4 KiB sector-padding spec
  let walPath : System.FilePath := "/tmp/lean_uring_r17_wal.bin"
  try IO.FS.removeFile walPath catch _ => pure ()
  let padSpec : Uring.Daemon.LinuxWal.DirectPadSpec := {
    blockSize := 4096
    padTotal := fun n =>
      let rem := n % 4096
      if rem == 0 then 0 else 4096 - rem
    padHeader := fun total =>
      let hdr := ByteArray.emptyWithCapacity 4
      hdr.push 0x50 |>.push 0x41 |>.push ((total >>> 8).toUInt8) |>.push total.toUInt8
  }
  let wal ← Uring.Daemon.LinuxWal.openStrict walPath (directPad? := some padSpec)
  let frame1 := "r17-wal-frame-one".toUTF8
  let frame2 := "r17-wal-frame-two".toUTF8
  let _ ← wal.writeChunks #[frame1] true
  let _ ← wal.writeChunks #[frame2] false
  wal.fsyncAll
  wal.truncate 0
  let _ ← wal.writeChunks #[frame1, frame2] true
  wal.close
  let walBytes ← IO.FS.readBinFile walPath
  try IO.FS.removeFile walPath catch _ => pure ()
  if walBytes.size < frame1.size + frame2.size then
    throw (IO.userError s!"R17 LinuxWal size too small: {walBytes.size}")
  if walBytes.extract 0 (frame1.size + frame2.size) != frame1 ++ frame2 then
    throw (IO.userError "R17 LinuxWal content mismatch")

  -- 2. `Uring.Daemon.LinuxReactor`: unified single-ring TCP echo + WAL commit
  let rWalPath : System.FilePath := "/tmp/lean_uring_r17_reactor_wal.bin"
  try IO.FS.removeFile rWalPath catch _ => pure ()
  let nextCidRef ← IO.mkRef (1 : UInt64)
  let outBufRef ← IO.mkRef (ByteArray.empty)
  let evRef ← IO.mkRef (0 : UInt8)
  let transport : Uring.Daemon.LinuxReactor.SansIoTransport := {
    onConnOpen := fun _fd => do
      let cid ← nextCidRef.get
      nextCidRef.set (cid + 1)
      return cid
    onConnFeed := fun _cid bytes => do
      if !bytes.isEmpty then
        outBufRef.modify (· ++ bytes)
        evRef.set 1
    takeConnOut := fun _cid maxBytes => do
      let cur ← outBufRef.get
      if cur.isEmpty then return ByteArray.empty
      let take := min cur.size maxBytes.toNat
      outBufRef.set (cur.extract take cur.size)
      return cur.extract 0 take
    connShouldClose := fun _cid => pure false
    onConnClose := fun _cid => pure ()
    popEvent := do
      let ev ← evRef.get
      if ev != 0 then evRef.set 0
      return ev
  }
  let drv ← Uring.Daemon.LinuxReactor.openStrict
    "127.0.0.1" 0 rWalPath (pure transport) (directPad? := some padSpec)
  try
    -- Write WAL chunk directly through the unified reactor ring
    let _ ← drv.commitWalChunks #[frame1] true
    -- Spawn a loopback TCP client on a worker thread, echo through `LinuxReactorDriver`
    let ping := "r17-unified-ping".toUTF8
    let port := drv.boundPort
    let cliTask ← IO.asTask (prio := .dedicated) do
      Reactor.run (entries := 16) (bufferSlots := 4) (bufferSize := 1024) do
        Switch.run fun sw => do
          let cli ← Socket.connectLoopback sw port
          cli.sendAll ping
          let got ← cli.recv 64
          cli.close
          return got
    let mut echoed := false
    for _ in [:40] do
      let ev ← drv.pollEvent 50
      if ev == 1 then
        drv.flushOutbound
        echoed := true
        break
    let got ← IO.ofExcept (← IO.wait cliTask)
    if !echoed || got != ping then
      throw (IO.userError s!"R17 LinuxReactor echo failed: echoed={echoed}, got={String.fromUTF8! got}")
  finally
    drv.close
    try IO.FS.removeFile rWalPath catch _ => pure ()
  IO.println "[PASS] R17 Uring.Daemon (LinuxWal + unified single-ring LinuxReactor TCP echo & WAL)"

/-- R18: `LinuxReactorDriver` overlapped async WAL group-commit (`enqueueWalFrame` →
`dispatchStagedWal` → `pollEvent` → `takeWalCompletions`), multi-slice >64 KiB WAL commit,
and write-heavy >300 KiB client request proving `ConnBackpressure` never deadlocks. -/
def testRegDaemonAsyncGroupCommitAndBackpressure : IO Unit := do
  let rWalPath : System.FilePath := "/tmp/lean_uring_r18_reactor_wal.bin"
  try IO.FS.removeFile rWalPath catch _ => pure ()
  let padSpec : Uring.Daemon.LinuxWal.DirectPadSpec := {
    blockSize := 4096
    padTotal := fun n =>
      let rem := n % 4096
      if rem == 0 then 0 else 4096 - rem
    padHeader := fun total =>
      let hdr := ByteArray.emptyWithCapacity 4
      hdr.push 0x50 |>.push 0x41 |>.push ((total >>> 8).toUInt8) |>.push total.toUInt8
  }
  -- 1. Transport accumulating a 300 KiB inbound client payload (> 256 KiB highWater!)
  --    and replying with a tiny 4-byte "ACK!" (previously deadlocked `ConnBackpressure`!)
  let targetInbound : Nat := 300 * 1024
  let nextCidRef ← IO.mkRef (1 : UInt64)
  let recvTotalRef ← IO.mkRef (0 : Nat)
  let outBufRef ← IO.mkRef ByteArray.empty
  let evRef ← IO.mkRef (0 : UInt8)
  let transport : Uring.Daemon.LinuxReactor.SansIoTransport := {
    onConnOpen := fun _fd => do
      let cid ← nextCidRef.get
      nextCidRef.set (cid + 1)
      return cid
    onConnFeed := fun _cid bytes => do
      if !bytes.isEmpty then
        let tot ← recvTotalRef.modifyGet fun c => (c + bytes.size, c + bytes.size)
        if tot ≥ targetInbound then
          outBufRef.set "ACK!".toUTF8
          evRef.set 1
    takeConnOut := fun _cid maxBytes => do
      let cur ← outBufRef.get
      if cur.isEmpty then return ByteArray.empty
      let take := min cur.size maxBytes.toNat
      outBufRef.set (cur.extract take cur.size)
      return cur.extract 0 take
    connShouldClose := fun _cid => pure false
    onConnClose := fun _cid => pure ()
    popEvent := do
      let ev ← evRef.get
      if ev != 0 then evRef.set 0
      return ev
  }
  let drv ← Uring.Daemon.LinuxReactor.openStrict
    "127.0.0.1" 0 rWalPath (pure transport) (directPad? := some padSpec)
  try
    -- 1a. Non-blocking overlapped async WAL group-commit (2 staged frames -> 1 batch)
    let f1 := "r18-async-frame-1".toUTF8
    let f2 := "r18-async-frame-2".toUTF8
    drv.enqueueWalFrame 101 f1
    drv.enqueueWalFrame 102 f2
    let some bid ← drv.dispatchStagedWal true
      | throw (IO.userError "R18 dispatchStagedWal returned none")
    let mut committedReqs : List UInt64 := []
    for _ in [:20] do
      let _ ← drv.pollEvent 20
      let done ← drv.takeWalCompletions
      for ev in done do
        match ev with
        | .committed b _ reqs =>
          if b == bid then committedReqs := reqs
        | .ioFailed _ reason => throw (IO.userError s!"R18 async WAL failed: {reason}")
        | .stillPending => pure ()
      if !committedReqs.isEmpty then break
    if committedReqs != [101, 102] then
      throw (IO.userError s!"R18 expected async WAL reqs [101, 102], got {committedReqs}")

    -- 1b. Multi-slice >64 KiB WAL commit (130 KiB)
    let bigWal := ByteArray.mk <| Array.replicate (130 * 1024) 0x5A
    let nBig ← drv.commitWalChunks #[bigWal] true
    if nBig != bigWal.size then
      throw (IO.userError s!"R18 big WAL commit size mismatch: {nBig} vs {bigWal.size}")

    -- 1c. Write-heavy 300 KiB client request (> 256 KiB highWater) + 4B "ACK!" reply
    let port := drv.boundPort
    let bigPayload := ByteArray.mk <| Array.replicate targetInbound 0x42
    let cliTask ← IO.asTask (prio := .dedicated) do
      Reactor.run (entries := 32) (bufferSlots := 8) (bufferSize := 16384) do
        Switch.run fun sw => do
          let cli ← Socket.connectLoopback sw port
          cli.sendAll bigPayload
          let got ← cli.recv 64
          cli.close
          return got
    let mut acked := false
    for _ in [:120] do
      let ev ← drv.pollEvent 50
      if ev == 1 then
        drv.flushOutbound
        acked := true
        break
    let got ← IO.ofExcept (← IO.wait cliTask)
    if !acked || String.fromUTF8! got != "ACK!" then
      throw (IO.userError s!"R18 write-heavy client failed: acked={acked}, got={String.fromUTF8! got}")
  finally
    drv.close
    try IO.FS.removeFile rWalPath catch _ => pure ()
  IO.println "[PASS] R18 LinuxReactor async group-commit ([101,102]), 130KiB multi-slice WAL, 300KiB write-heavy client"

/-- R19: Multi-threaded `SIGTERM` delivery via async-signal-safe `eventfd` (`kill -TERM $PPID`),
external `wakeFd?` instant wakeup (< 500 ms vs 5s poll timeout), `waitWalCompletions` drain barrier
preserving deferred transport events, `maxAsyncWalBytes` oversized rejection, and `enqueueWalChunks`. -/
def testRegDaemonSignalsWakeAndWaitWal : IO Unit := do
  let rWalPath : System.FilePath := "/tmp/lean_uring_r19_reactor_wal.bin"
  try IO.FS.removeFile rWalPath catch _ => pure ()
  let padSpec : Uring.Daemon.LinuxWal.DirectPadSpec := {
    blockSize := 4096
    padTotal := fun n =>
      let rem := n % 4096
      if rem == 0 then 0 else 4096 - rem
    padHeader := fun total =>
      let hdr := ByteArray.emptyWithCapacity 4
      hdr.push 0x50 |>.push 0x41 |>.push ((total >>> 8).toUInt8) |>.push total.toUInt8
  }
  let deferredEvRef ← IO.mkRef (7 : UInt8)
  let transport : Uring.Daemon.LinuxReactor.SansIoTransport := {
    onConnOpen := fun _fd => pure 1
    onConnFeed := fun _cid _bytes => pure ()
    takeConnOut := fun _cid _maxBytes => pure ByteArray.empty
    connShouldClose := fun _cid => pure false
    onConnClose := fun _cid => pure ()
    popEvent := do
      let ev ← deferredEvRef.get
      if ev != 0 then deferredEvRef.set 0
      return ev
  }
  let wakeFd ← Posix.eventfdCreate
  let drv ← Uring.Daemon.LinuxReactor.openStrict
    "127.0.0.1" 0 rWalPath (pure transport) (directPad? := some padSpec) (wakeFd? := some wakeFd)
  try
    -- 1. `maxAsyncWalBytes` & oversized frame rejection
    let maxBytes := drv.maxAsyncWalBytes
    if maxBytes != 61440 then
      throw (IO.userError s!"R19 unexpected maxAsyncWalBytes={maxBytes}")
    let oversizedRejected ←
      try
        drv.enqueueWalFrame 1 (ByteArray.mk (Array.replicate (maxBytes + 1) 0xAA))
        pure false
      catch _ => pure true
    if !oversizedRejected then
      throw (IO.userError "R19 expected oversized enqueueWalFrame to fail")

    -- 2. `enqueueWalChunks` + `dispatchStagedWal` (0 syscalls) + `waitWalCompletions`
    --    MUST NOT pop `deferredEvRef` (7)!
    drv.enqueueWalChunks 201 #["r19-part-a-".toUTF8, "part-b".toUTF8]
    let some bid ← drv.dispatchStagedWal true
      | throw (IO.userError "R19 dispatchStagedWal returned none")
    let wevs ← drv.waitWalCompletions
    let committedOk := wevs.any fun ev =>
      match ev with
      | .committed b _ reqs => b == bid && reqs == [201]
      | _ => false
    if !committedOk then
      throw (IO.userError "R19 waitWalCompletions missed committed batch 201")
    if (← deferredEvRef.get) != 7 then
      throw (IO.userError "R19 waitWalCompletions unexpectedly consumed transport.popEvent!")
    -- Consume the deferred event so `pollEvent` can sleep for `wakeFd?`
    let evPop ← drv.pollEvent 50
    if evPop != 7 then
      throw (IO.userError s!"R19 expected deferred event 7, got {evPop}")

    -- 3. External `wakeFd?` wakes `pollEvent 5000` immediately (< 500 ms)
    let wakeTask ← IO.asTask (prio := .dedicated) do
      IO.sleep 20
      Posix.eventfdSignal wakeFd
    let t0 ← IO.monoMsNow
    let _ ← drv.pollEvent 5000
    let dtWake := (← IO.monoMsNow) - t0
    let _ ← IO.ofExcept (← IO.wait wakeTask)
    let wakeFired ← drv.takeWakeFired
    if !wakeFired || dtWake ≥ 1000 then
      throw (IO.userError s!"R19 wakeFd failed: fired={wakeFired}, elapsed={dtWake}ms")

    -- 4. Real OS `SIGTERM` (`kill -TERM $PPID`) caught safely in multi-threaded Lean 4 process!
    let termChild ← IO.Process.spawn {
      cmd := "/bin/sh"
      args := #["-c", "sleep 0.02; kill -TERM $PPID"]
    }
    let t1 ← IO.monoMsNow
    let sigEv ← drv.pollEvent 5000
    let dtSig := (← IO.monoMsNow) - t1
    let _ ← termChild.wait
    if sigEv != 5 || dtSig ≥ 1000 then
      throw (IO.userError s!"R19 SIGTERM handling failed: ev={sigEv}, elapsed={dtSig}ms")
  finally
    drv.close
    try Posix.closeFd wakeFd catch _ => pure ()
    try IO.FS.removeFile rWalPath catch _ => pure ()
  IO.println "[PASS] R19 Multi-threaded SIGTERM eventfd, wakeFd instant wakeup, waitWalCompletions & maxAsyncWalBytes"

def main : IO UInt32 := do
  IO.println "=== M0 + M1 + M2 + M5 + M6: lean-io-uring test suite ==="

  -- M0 checks
  let g4 : RingGeometry := ⟨2, by decide, by decide⟩
  let g8 : RingGeometry := ⟨3, by decide, by decide⟩
  let (resFifo, _) := (runNopRoundTrip (m := SimM) 100 4).run (SimWorld.init g4 g8 .fifo)
  let nFifo ← expectOk "Sim FIFO" resFifo
  IO.println s!"[PASS] M0.1 Sim FIFO (cap=4, 100 NOPs, 25x wrap-around): reaped={nFifo}"

  let (resLifo, _) := (runNopRoundTrip (m := SimM) 100 4).run (SimWorld.init g4 g8 .lifo)
  let nLifo ← expectOk "Sim LIFO" resLifo
  IO.println s!"[PASS] M0.2 Sim LIFO adversarial reorder (100 NOPs): reaped={nLifo}"

  let (resOvf, _) := (runNopRoundTrip (m := SimM) 64 8).run (SimWorld.init g8 g4 .lifo)
  let nOvf ← expectOk "Sim CQ overflow" resOvf
  IO.println s!"[PASS] M0.3 Sim CQ overflow/NODROP (sq=8, cq=4, 64 NOPs): reaped={nOvf}"

  let ring ← LinuxRing.openRing 8
  IO.println s!"[INFO] Linux io_uring opened: sq_entries={ring.sqGeometry.cap}, cq_entries={ring.cqGeometry.cap}, no_sqarray={ring.noSqArray}, features=0x{String.ofList (Nat.toDigits 16 ring.features.toNat)}"
  let resLinux ← (runNopRoundTrip (m := LinuxM) 1000 8).run ring
  ring.close
  let nLinux ← expectOk "Linux NOP round-trip" resLinux
  IO.println s!"[PASS] M0.4 Linux io_uring (cap=8, 1000 NOPs, 125x wrap-around): reaped={nLinux}"

  -- M1 checks
  testCoreEngineSim
  testLinuxFileRW
  testLinuxFixedBuffers
  testLinuxTcpSockets
  testLinuxAsyncCancel

  -- M2 checks
  testM2FlowCopyFile
  testM2ParallelFileCopy
  testM2ConcurrentTcpEcho
  testM2SwitchCancelOnError
  testM2AsyncRingBridge

  -- M5 checks
  testM5AsyncOpenat
  testM5FixedFiles
  testM5TimeoutSleep
  testM5LinkedTimeout

  -- M6 checks
  testM6MultishotAccept
  testM6ProvidedBufRing
  testM6Sqpoll

  -- M11 checks
  testM11StdAsyncAdapter

  -- M12 checks
  testM12MultishotRecv
  testM12DirectDescriptors
  testM12SendZeroCopy
  testM12Splice
  testM12FilesystemOps

  -- Hardening regression checks (R1–R16)
  testRegSqpollBackpressure
  testRegSwitchCancelMultishot
  testRegClosedHandleGuard
  testRegTwoSlotSmallPool
  testRegAsyncRingBackpressureAndSelectCancel
  testRegMultishotSerializationAndIsolation
  testRegAsyncRingMinEntries
  testRegSwitchSleepAndTimeoutCancel
  testRegFileReadAtChunking
  testRegAsyncRingManagedBuffers
  testRegStructuredErrno
  testRegIpv6ConnectAndAsyncSize
  testRegMultishotBackpressure
  testRegSpscThreadGuard
  testRegDirectUnalignedAndSoak
  testRegDaemonNetworkingHelpers
  testRegDaemonWalAndReactor
  testRegDaemonAsyncGroupCommitAndBackpressure
  testRegDaemonSignalsWakeAndWaitWal

  IO.println "=== All M0 + M1 + M2 + M5 + M6 + M11 + M12 + R1–R19 checks passed ==="
  return 0
