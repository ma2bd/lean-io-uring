import Uring.Core
import Uring.RegionState

/-!
# Pure Sans-I/O Linked `io_uring` WAL Commit Engine (`Uring/Daemon/WalEngine.lean`)

Layer 2 pure, zero-`IO`, zero-FFI WAL commit engine built directly on `Uring.CoreEngine`
and pinned fixed-buffer `Uring.RegionState` over any `[Monad m] [Uring.RingMem m]`.

Supports both:
- **Linked buffered commits (`sync = true`):** `IORING_OP_WRITE_FIXED (IOSQE_IO_LINK)` +
  `IORING_OP_FSYNC (FsyncFlags.datasync)` flushed in a single `io_uring_enter(2)`.
- **Single-SQE `O_DIRECT | O_DSYNC` commits (`sync = false` on an `O_DIRECT | O_DSYNC` fd):**
  single `IORING_OP_WRITE_FIXED` SQE with hardware FUA/flush inline and zero `io-wq` thread punt.

Handles arbitrary completion reordering (including adversarial LIFO where `fsync` completes
before `writeFixed`), unconditionally reclaims and releases pinned DMA slots, and surfaces
any short write or negative kernel `errno` fail-closed. Composed with
`Uring.Spec.EndToEnd_system_safety` in `Uring.Spec.DaemonWalBridge`.
-/

namespace Uring.Daemon.WalEngine

open Uring

/-- Linux `IORING_FSYNC_DATASYNC` flag (`Uring.FsyncFlags.datasync`, ABI-checked against
`<linux/io_uring.h>` by `c/abi_check.c`). -/
abbrev fsyncDatasyncFlag : UInt32 := Uring.FsyncFlags.datasync

/-- Tag identifying each WAL SQE inside `Uring.InFlightTable`. -/
inductive WalOpKind where
  /-- `IORING_OP_WRITE_FIXED` writing a WAL frame/batch from a pinned registered slot. -/
  | writeFrame
  /-- `IORING_OP_FSYNC` flushing data/metadata to durable storage. -/
  | fsyncWal
  deriving DecidableEq, Inhabited

/-- Pure userspace state of the `io_uring` WAL engine (ring cursors + generational table +
pinned fixed-buffer ownership tracker). -/
structure UringWalState where
  /-- Verified SPSC ring cursors and generational `InFlightTable`. -/
  engine : CoreEngine WalOpKind
  /-- Pinned fixed-buffer slot ownership state machine (`free → userOwned → kernelInFlight → ...`). -/
  region : RegionState

/-- Tracking handle for one in-flight linked `writeFixed → fsync` (or single-SQE `O_DIRECT|O_DSYNC`) WAL commit. -/
structure PendingWalCommit where
  /-- Pinned fixed-buffer slot loaned to kernel DMA for `writeFixed`. -/
  slot          : SlotId
  /-- 64-bit generational `user_data` token for the `writeFixed` SQE. -/
  writeTok      : UInt64
  /-- Optional 64-bit generational `user_data` token for the linked `fsync` SQE (`some` iff `sync = true`). -/
  fsyncTok?     : Option UInt64
  /-- Exact expected byte count to verify against `writeFixed`'s CQE `res`. -/
  expectedBytes : UInt32
  deriving DecidableEq

namespace UringWalState

/-- Initialize a `UringWalState` on any `[RingMem m]` backend with `slotCount × slotSize` pinned buffers. -/
def init {m : Type → Type} [Monad m] [RingMem m]
    (slotCount : Nat) (slotSize : UInt32) (registered : Bool := true) : m UringWalState := do
  let eng ← CoreEngine.init (α := WalOpKind)
  return { engine := eng, region := RegionState.init slotCount slotSize registered }

/-- Whether all pinned DMA slots and in-flight SQEs have been drained (required before teardown/unregister). -/
@[inline] def isCleanForTeardown (st : UringWalState) : Bool :=
  st.region.inFlightCount == 0 && st.engine.inFlightCount == 0

/-- Allocate a free pinned fixed-buffer slot (`free → userOwned`). -/
def allocSlot (st : UringWalState) : Except String (SlotId × UringWalState) :=
  match st.region.alloc with
  | none => .error "io_uring WAL pinned buffer pool exhausted"
  | some (s, reg') => .ok (s, { st with region := reg' })

/-- Release a `userOwned` pinned slot back to `free` (e.g. if submission fails before DMA). -/
def releaseSlot (st : UringWalState) (slot : SlotId) : Except String UringWalState :=
  (st.region.release slot).map fun reg' => { st with region := reg' }

/-- Submit a linked `IORING_OP_WRITE_FIXED` (`IOSQE_IO_LINK` when `sync = true`) +
`IORING_OP_FSYNC` (`IORING_FSYNC_DATASYNC`) pair in a **single `CoreEngine.flush`**
(`1` `io_uring_enter(2)` syscall), transitioning `slot` from `userOwned` to `kernelInFlight`.

Precondition: `slot` is `userOwned` and already populated with `frameLen` bytes at `slotAddr`. -/
def submitLinkedWrite {m : Type → Type} [Monad m] [RingMem m]
    (st : UringWalState) (fd : Int32) (slot : SlotId) (slotAddr : UInt64)
    (frameLen : UInt32) (offset : UInt64) (sync : Bool) :
    m (Except String (PendingWalCommit × UringWalState)) := do
  let writeFlags := if sync then SqeFlags.ioLink else SqeFlags.none
  let writeOp : CoreOp := .writeFixed fd slot.index.toUInt16 slotAddr frameLen offset
  match ← st.engine.submitOp writeOp .writeFrame (some slot) writeFlags with
  | .error e => return .error s!"io_uring WAL writeFixed: {e}"
  | .ok (wTok, eng1) =>
    match st.region.markInFlight slot wTok with
    | .error e => return .error s!"io_uring WAL markInFlight: {e}"
    | .ok reg1 =>
      let (fTok?, eng2, need) ←
        if sync then
          match ← eng1.submitOp (.fsync fd FsyncFlags.datasync) .fsyncWal none SqeFlags.none with
          | .error e =>
            -- Do NOT flush `eng1`: `sqTail` has not been published yet, so leaving it
            -- unpublished allows the caller to cleanly restore `st` and release `slot`
            -- without stranding an in-flight kernel DMA or unreaped CQE.
            return .error s!"io_uring WAL fsync: {e}"
          | .ok (fTok, eng2) => pure (some fTok, eng2, (2 : UInt32))
        else
          pure (none, eng1, (1 : UInt32))
      match ← eng2.flush need false with
      | .error e => return .error s!"io_uring WAL enter: {e}"
      | .ok (_, eng3) =>
        return .ok ({ slot, writeTok := wTok, fsyncTok? := fTok?, expectedBytes := frameLen },
                    { engine := eng3, region := reg1 })

/-- Bounded CQE reaping loop for `reapLinkedCommit` (public for formal refinement proofs). -/
def reapLoop {m : Type → Type} [Monad m] [RingMem m]
    (pending : PendingWalCommit) (totalExpected : Nat) :
    Nat → Nat → UringWalState → Option Int32 → Option Int32 →
    m (Except String (UringWalState × Option Int32 × Option Int32))
  | 0, _, cur, wRes, fRes => return .ok (cur, wRes, fRes)
  | fuel + 1, reaped, cur, wRes, fRes => do
    if reaped ≥ totalExpected then
      return .ok (cur, wRes, fRes)
    match ← cur.engine.reapOne with
    | .error e => return .error s!"io_uring WAL reapOne error: {e}"
    | .ok none =>
      let need := (totalExpected - reaped).toUInt32
      match ← cur.engine.flush need false with
      | .error e => return .error s!"io_uring WAL wait-flush error: {e}"
      | .ok (_, eng') => reapLoop pending totalExpected fuel reaped { cur with engine := eng' } wRes fRes
    | .ok (some (comp, eng')) =>
      let cur1 := { cur with engine := eng' }
      if comp.token == pending.writeTok then
        match cur1.region.reclaimFromKernel pending.slot comp.token with
        | .error e => return .error s!"io_uring WAL reclaim slot failed: {e}"
        | .ok reg1 =>
          match reg1.release pending.slot with
          | .error e => return .error s!"io_uring WAL release slot failed: {e}"
          | .ok reg2 =>
            reapLoop pending totalExpected fuel (reaped + 1) { cur1 with region := reg2 } (some comp.cqe.res) fRes
      else if pending.fsyncTok? == some comp.token then
        reapLoop pending totalExpected fuel (reaped + 1) cur1 wRes (some comp.cqe.res)
      else
        return .error s!"io_uring WAL unexpected CQE token={comp.token}"

/-- Reap all CQEs belonging to `pending` (handling arbitrary completion order, including
adversarial `LIFO`), unconditionally reclaiming and releasing `pending.slot` once `writeTok`
completes, and validating that `writeFixed` wrote all `expectedBytes` and `fsync` returned `0`.
Any short write or negative kernel `errno` (`-EIO`, `-ENOSPC`, `-ECANCELED`) returns `.error`
so the caller poisons fail-closed. -/
def reapLinkedCommit {m : Type → Type} [Monad m] [RingMem m]
    (st : UringWalState) (pending : PendingWalCommit) :
    m (Except String (UInt32 × UringWalState)) := do
  let totalExpected : Nat := if pending.fsyncTok?.isSome then 2 else 1
  match ← reapLoop pending totalExpected 8 0 st none none with
  | .error e => return .error e
  | .ok (cur, writeRes?, fsyncRes?) =>
    match writeRes? with
    | none => return .error "io_uring WAL missing writeFixed CQE"
    | some wRes =>
      if wRes < 0 then
        return .error s!"io_uring WAL writeFixed errno={wRes}"
      if wRes != pending.expectedBytes.toInt32 then
        return .error s!"io_uring WAL short write: {wRes}/{pending.expectedBytes}"
      match pending.fsyncTok? with
      | none => return .ok (pending.expectedBytes, cur)
      | some _ =>
        match fsyncRes? with
        | none => return .error "io_uring WAL missing linked fsync CQE"
        | some fRes =>
          if fRes < 0 then
            return .error s!"io_uring WAL fsync errno={fRes}"
          return .ok (pending.expectedBytes, cur)

/-- Submit and reap a standalone full `IORING_OP_FSYNC` (`flags = 0`, full data + metadata
sync, used after `ftruncate(2)` during torn-tail recovery or checkpoint rotation). -/
def submitAndReapFsyncAll {m : Type → Type} [Monad m] [RingMem m]
    (st : UringWalState) (fd : Int32) : m (Except String UringWalState) := do
  match ← st.engine.submitOp (.fsync fd 0) .fsyncWal none SqeFlags.none with
  | .error e => return .error s!"io_uring WAL fsyncAll: {e}"
  | .ok (fTok, eng1) =>
    match ← eng1.flush 1 false with
    | .error e => return .error s!"io_uring WAL enter(fsyncAll): {e}"
    | .ok (_, eng2) =>
      match ← eng2.reapOne with
      | .error e => return .error s!"io_uring WAL reap(fsyncAll): {e}"
      | .ok none => return .error "io_uring WAL missing fsyncAll CQE"
      | .ok (some (comp, eng3)) =>
        let st' := { st with engine := eng3 }
        if comp.token != fTok then
          return .error s!"io_uring WAL unexpected fsyncAll token={comp.token}"
        if comp.cqe.res < 0 then
          return .error s!"io_uring WAL fsyncAll errno={comp.cqe.res}"
        return .ok st'

/-- State-preserving bounded CQE reaping loop: always returns the latest `UringWalState` even
on `.error` so Layer 4 callers (`Uring.Daemon.LinuxWal`) never restore a stale `cqHead` or
stale `RegionState` after partial reaping or `-EIO` / short-write failures. -/
def reapLoopState {m : Type → Type} [Monad m] [RingMem m]
    (pending : PendingWalCommit) (totalExpected : Nat) :
    Nat → Nat → UringWalState → Option Int32 → Option Int32 →
    m (Except String (Option Int32 × Option Int32) × UringWalState)
  | 0, _, cur, wRes, fRes => return (.ok (wRes, fRes), cur)
  | fuel + 1, reaped, cur, wRes, fRes => do
    if reaped ≥ totalExpected then
      return (.ok (wRes, fRes), cur)
    let ⟨eng, reg⟩ := cur
    match ← eng.reapOneLinear with
    | .error e => return (.error s!"io_uring WAL reapOne error: {e}", { engine := eng, region := reg })
    | .ok (none, eng') =>
      let need := (totalExpected - reaped).toUInt32
      match ← eng'.flush need false with
      | .error e => return (.error s!"io_uring WAL wait-flush error: {e}", { engine := eng', region := reg })
      | .ok (_, eng'') => reapLoopState pending totalExpected fuel reaped { engine := eng'', region := reg } wRes fRes
    | .ok (some comp, eng') =>
      let cur1 : UringWalState := { engine := eng', region := reg }
      if comp.token == pending.writeTok then
        match cur1.region.reclaimFromKernel pending.slot comp.token with
        | .error e => return (.error s!"io_uring WAL reclaim slot failed: {e}", cur1)
        | .ok reg1 =>
          match reg1.release pending.slot with
          | .error e => return (.error s!"io_uring WAL release slot failed: {e}", { cur1 with region := reg1 })
          | .ok reg2 =>
            reapLoopState pending totalExpected fuel (reaped + 1) { cur1 with region := reg2 } (some comp.cqe.res) fRes
      else if pending.fsyncTok? == some comp.token then
        reapLoopState pending totalExpected fuel (reaped + 1) cur1 wRes (some comp.cqe.res)
      else
        return (.error s!"io_uring WAL unexpected CQE token={comp.token}", cur1)

/-- State-preserving variant of `reapLinkedCommit`: always returns the updated `UringWalState`
alongside the `Except String UInt32` result so kernel ring cursors and reclaimed DMA slots are
never rolled back on `-EIO` or short writes. -/
def reapLinkedCommitState {m : Type → Type} [Monad m] [RingMem m]
    (st : UringWalState) (pending : PendingWalCommit) :
    m (Except String UInt32 × UringWalState) := do
  let totalExpected : Nat := if pending.fsyncTok?.isSome then 2 else 1
  match ← reapLoopState pending totalExpected 8 0 st none none with
  | (.error e, cur) => return (.error e, cur)
  | (.ok (writeRes?, fsyncRes?), cur) =>
    match writeRes? with
    | none => return (.error "io_uring WAL missing writeFixed CQE", cur)
    | some wRes =>
      if wRes < 0 then
        return (.error s!"io_uring WAL writeFixed errno={wRes}", cur)
      if wRes.toUInt32 != pending.expectedBytes then
        return (.error s!"io_uring WAL short write: {wRes}/{pending.expectedBytes}", cur)
      match pending.fsyncTok? with
      | none => return (.ok pending.expectedBytes, cur)
      | some _ =>
        match fsyncRes? with
        | none => return (.error "io_uring WAL missing linked fsync CQE", cur)
        | some fRes =>
          if fRes < 0 then
            return (.error s!"io_uring WAL fsync errno={fRes}", cur)
          return (.ok pending.expectedBytes, cur)

/-- State-preserving variant of `submitAndReapFsyncAll`: always returns the latest `UringWalState`
even if `fsync` completes with a negative `errno`. -/
def submitAndReapFsyncAllState {m : Type → Type} [Monad m] [RingMem m]
    (st : UringWalState) (fd : Int32) : m (Except String Unit × UringWalState) := do
  let ⟨eng0, reg0⟩ := st
  match ← eng0.submitOp (.fsync fd 0) .fsyncWal none SqeFlags.none with
  | .error e => return (.error s!"io_uring WAL fsyncAll: {e}", { engine := eng0, region := reg0 })
  | .ok (fTok, eng1) =>
    match ← eng1.flush 1 false with
    | .error e => return (.error s!"io_uring WAL enter(fsyncAll): {e}", { engine := eng1, region := reg0 })
    | .ok (_, eng2) =>
      match ← eng2.reapOneLinear with
      | .error e => return (.error s!"io_uring WAL reap(fsyncAll): {e}", { engine := eng2, region := reg0 })
      | .ok (none, eng3) => return (.error "io_uring WAL missing fsyncAll CQE", { engine := eng3, region := reg0 })
      | .ok (some comp, eng3) =>
        let st' : UringWalState := { engine := eng3, region := reg0 }
        if comp.token != fTok then
          return (.error s!"io_uring WAL unexpected fsyncAll token={comp.token}", st')
        if comp.cqe.res < 0 then
          return (.error s!"io_uring WAL fsyncAll errno={comp.cqe.res}", st')
        return (.ok (), st')

/-- Zero-size dummy state for linear `IO.Ref.swap` in Layer 4 (`Uring.Daemon.LinuxWal`) so the
`IO.Ref` never retains a second reference (`RC = 2`) to `engine.table.slots` during mutations. -/
def emptyDummy : UringWalState :=
  let g : RingGeometry := ⟨1, by omega, by omega⟩
  { engine := { ring := { sqGeometry := g, cqGeometry := g }, table := InFlightTable.init 0 }
    region := RegionState.init 0 0 false }

end UringWalState

end Uring.Daemon.WalEngine
