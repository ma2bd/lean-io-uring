/-
  Uring/Region.lean

  Runtime Pinned Fixed-Buffer Slab Allocator (`RegionPool`) pairing the backing C
  page-aligned arena (`RawRegion`, `Uring/FFI.lean`) with the pure ownership tracker
  (`RegionState`, `Uring/RegionState.lean`).

  Crucially:
    - Userspace `writeBytes` / `readBytes` are ONLY permitted in `userOwned`.
    - Cancellation (`markCancelling`) does NOT reclaim a buffer; ownership
      returns to `userOwned` ONLY after the original operation's CQE is reaped.
    - `destroy` and `unregister` refuse to unmap while any slot is still `kernelInFlight`
      or `cancelling` (`T5d_zero_inFlightCount_iff_no_kernel_slots`).
-/
import Uring.RegionState
import Uring.FFI

namespace Uring

/-- Runtime pinned buffer pool pairing a `RawRegion` arena with `RegionState` ownership tracking. -/
structure RegionPool where
  /-- Backing page-aligned pinned C memory arena (`RawRegion`). -/
  raw   : RawRegion
  /-- Pure ownership state machine tracking every slot's lifecycle. -/
  state : RegionState

namespace RegionPool

/-- Allocate a page-aligned pinned slab of `slotCount × slotSize` bytes. -/
def create (slotCount : UInt32) (slotSize : UInt32) : IO RegionPool := do
  let raw ← RawRegion.alloc slotCount slotSize
  return { raw := raw, state := RegionState.init slotCount.toNat slotSize false }

/-- Register all slab slots with the Linux kernel via `IORING_REGISTER_BUFFERS`. -/
def register (pool : RegionPool) (ring : LinuxRing) : IO RegionPool := do
  ring.registerBuffers pool.raw
  return { pool with state := { pool.state with registered := true } }

/-- Unregister fixed buffers from the kernel (refuses if any slot is still in-flight). -/
def unregister (pool : RegionPool) (ring : LinuxRing) : IO RegionPool := do
  if pool.state.inFlightCount > 0 then
    throw (IO.userError s!"Cannot unregister buffers while {pool.state.inFlightCount} slots are in-flight")
  ring.unregisterBuffers
  return { pool with state := { pool.state with registered := false } }

/-- Unmap the backing arena (refuses if any slot is still in-flight with the kernel). -/
def destroy (pool : RegionPool) : IO Unit := do
  if pool.state.inFlightCount > 0 then
    throw (IO.userError s!"Cannot destroy RegionPool while {pool.state.inFlightCount} slots are in-flight")
  RawRegion.free pool.raw

def alloc (pool : RegionPool) : Option (SlotId × RegionPool) :=
  match pool.state.alloc with
  | none => none
  | some (s, st') => some (s, { pool with state := st' })

def markInFlight (pool : RegionPool) (s : SlotId) (tok : UInt64) : Except String RegionPool :=
  (pool.state.markInFlight s tok).map fun st' => { pool with state := st' }

def markCancelling (pool : RegionPool) (s : SlotId) (tok : UInt64) : Except String RegionPool :=
  (pool.state.markCancelling s tok).map fun st' => { pool with state := st' }

def reclaimFromKernel (pool : RegionPool) (s : SlotId) (tok : UInt64) : Except String RegionPool :=
  (pool.state.reclaimFromKernel s tok).map fun st' => { pool with state := st' }

def release (pool : RegionPool) (s : SlotId) : Except String RegionPool :=
  (pool.state.release s).map fun st' => { pool with state := st' }

/-- Get the raw memory address of a pinned slot (for SQE `addr` fields). -/
def slotAddr (pool : RegionPool) (s : SlotId) : BaseIO UInt64 :=
  RawRegion.slotAddr pool.raw s.index

/-- Copy bytes from Lean `ByteArray` into a `userOwned` pinned slot. -/
def writeBytes (pool : RegionPool) (s : SlotId) (data : ByteArray) (offset : UInt32 := 0) :
    IO (Except String Unit) := do
  match pool.state.checkUserOwned s with
  | .error e => return .error e
  | .ok () =>
    RawRegion.writeBytes pool.raw s.index offset data
    return .ok ()

/-- Copy `len` bytes out of a `userOwned` pinned slot into a fresh exclusive Lean `ByteArray`. -/
def readBytes (pool : RegionPool) (s : SlotId) (len : UInt32) (offset : UInt32 := 0) :
    IO (Except String ByteArray) := do
  match pool.state.checkUserOwned s with
  | .error e => return .error e
  | .ok () =>
    let bs ← RawRegion.readBytes pool.raw s.index offset len
    return .ok bs

end RegionPool

end Uring
