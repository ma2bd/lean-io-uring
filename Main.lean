/-
  Main.lean

  M0 verification & smoke-test suite:
    Runs the exact same generic `RingMem` NOP round-trip protocol against:
      1. Pure kernel simulator (FIFO, multi-wraparound)
      2. Pure kernel simulator (LIFO adversarial completion reordering)
      3. Pure kernel simulator (CQ overflow / IORING_FEAT_NODROP flush)
      4. Real Linux io_uring via minimal C FFI shim (1,000 batched NOPs)
-/
import Uring

open Uring

/--
  Generic NOP round-trip driver parameterized over ANY `RingMem` backend.
  Submits `totalOps` NOPs in batches of `batchSize` with unique generational
  `user_data` tokens and verifies every token returns `res == 0` exactly once.
-/
def runNopRoundTrip {m : Type → Type} [Monad m] [RingMem m]
    (totalOps batchSize : Nat) : m (Except String Nat) := do
  let mut st ← RingState.init
  let mut submitted : Nat := 0
  let mut reaped : Nat := 0
  let mut seen : Array Bool := Array.replicate totalOps false
  let mut guard : Nat := totalOps * 10 + 100

  while reaped < totalOps && guard > 0 do
    guard := guard - 1

    -- Enqueue up to `batchSize` NOPs into the SQ ring (zero syscalls while filling)
    let mut pushedThisRound : Nat := 0
    while submitted < totalOps && pushedThisRound < batchSize do
      let tok := UserData.pack (UInt32.ofNat (submitted + 1)) (UInt32.ofNat submitted)
      match ← st.tryPushSqe (RawSqe.nop tok) with
      | some st' =>
        st := st'
        submitted := submitted + 1
        pushedThisRound := pushedThisRound + 1
      | none =>
        break

    -- Publish SQEs via store_release(sq_tail) and invoke io_uring_enter
    let minComplete : UInt32 := if submitted > reaped then 1 else 0
    match ← st.submitAndWait minComplete with
    | .error e => return .error s!"submitAndWait failed: {e}"
    | .ok (_, st') => st := st'

    -- Reap all currently ready CQEs
    let mut draining := true
    while draining do
      match ← st.tryPopCqe with
      | none => draining := false
      | some (cqe, st') =>
        st := st'
        if !cqe.isOk then
          return .error s!"NOP failed with res={cqe.res}"
        let idx := (UserData.slotIdx cqe.userData).toNat
        let expectedGen := UInt32.ofNat (idx + 1)
        if UserData.gen cqe.userData != expectedGen then
          return .error s!"Corrupted generation for slot {idx}: got {UserData.gen cqe.userData}"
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

def main : IO UInt32 := do
  IO.println "=== M0: lean-io-uring smoke tests ==="

  -- 1. Simulator (FIFO, 25x wrap-around on 4-entry SQ)
  let g4 : RingGeom := ⟨2, by decide, by decide⟩
  let g8 : RingGeom := ⟨3, by decide, by decide⟩
  let (resFifo, _) := (runNopRoundTrip (m := SimM) 100 4).run (SimWorld.mkInit g4 g8 .fifo)
  match resFifo with
  | .error e => IO.eprintln s!"[FAIL] Sim FIFO: {e}"; return 1
  | .ok n => IO.println s!"[PASS] Sim FIFO (cap=4, 100 NOPs, 25x wrap-around): reaped={n}"

  -- 2. Simulator (LIFO adversarial reordering)
  let (resLifo, _) := (runNopRoundTrip (m := SimM) 100 4).run (SimWorld.mkInit g4 g8 .lifo)
  match resLifo with
  | .error e => IO.eprintln s!"[FAIL] Sim LIFO: {e}"; return 1
  | .ok n => IO.println s!"[PASS] Sim LIFO adversarial reorder (100 NOPs): reaped={n}"

  -- 3. Simulator (CQ overflow / NODROP semantics: sqCap=8 > cqCap=4)
  let (resOvf, _) := (runNopRoundTrip (m := SimM) 64 8).run (SimWorld.mkInit g8 g4 .lifo)
  match resOvf with
  | .error e => IO.eprintln s!"[FAIL] Sim CQ overflow: {e}"; return 1
  | .ok n => IO.println s!"[PASS] Sim CQ overflow/NODROP (sq=8, cq=4, 64 NOPs): reaped={n}"

  -- 4. Real Linux io_uring via minimal C shim
  let ring ← LinuxRing.openRing 8
  IO.println s!"[INFO] Linux io_uring opened: sq_entries={ring.sqGeom.cap}, cq_entries={ring.cqGeom.cap}, no_sqarray={ring.noSqArr}, features=0x{String.ofList (Nat.toDigits 16 ring.features.toNat)}"
  let resLinux ← (runNopRoundTrip (m := LinuxM) 1000 8).run ring
  ring.close
  match resLinux with
  | .error e => IO.eprintln s!"[FAIL] Linux io_uring NOP round-trip: {e}"; return 1
  | .ok n => IO.println s!"[PASS] Linux io_uring (cap=8, 1000 NOPs, 125x wrap-around): reaped={n}"

  IO.println "=== All M0 checks passed ==="
  return 0
