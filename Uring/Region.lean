/-
  Uring/Region.lean

  Pinned Fixed-Buffer Slab Allocator (`RegionPool`) with explicit ownership
  state transitions preventing data races and Lean 4 Perceus RC aliasing:

    free ──(alloc)──▶ userOwned ──(markInFlight)──▶ kernelInFlight tok
                         ▲                                 │
                         │                        (markCancelling)
                         │                                 ▼
                         └──────(reclaimFromKernel)─── cancelling tok

  Crucially:
    - Userspace `writeBytes` / `readBytes` are ONLY permitted in `userOwned`.
    - Cancellation (`markCancelling`) does NOT reclaim a buffer; ownership
      returns to `userOwned` ONLY after the original operation's CQE is reaped.
    - `freeRegion` refuses to unmap while any slot is still `kernelInFlight` or `cancelling`.
-/
import Uring.FFI

namespace Uring

/-- Lifecycle ownership state of a single pinned buffer slot. -/
inductive BufferState where
  /-- Slot is idle on the free list and unallocated. -/
  | free
  /-- Slot is exclusively owned by userspace (safe for `readBytes`/`writeBytes`). -/
  | userOwned
  /-- Slot is loaned to the Linux kernel for in-flight DMA under token `tok`. -/
  | kernelInFlight (tok : UInt64)
  /-- Cancellation requested for `tok`, but slot remains kernel-owned until its CQE drains. -/
  | cancelling (tok : UInt64)
  deriving Repr, DecidableEq

/-- Typed handle identifying a slot in a `RegionPool`. -/
structure SlotId where
  /-- Zero-based slot index inside the arena (`< slotCount`). -/
  index : UInt32
  deriving Repr, DecidableEq, Inhabited

def SlotId.toBufferIndex (s : SlotId) : UInt16 := s.index.toUInt16

/-- Pure ownership tracker for a `slotCount × slotSize` buffer pool (works in tests & proofs). -/
structure RegionState where
  /-- Total number of fixed-size slots in the slab. -/
  slotCount  : Nat
  /-- Byte size of each page-aligned buffer slot. -/
  slotSize   : UInt32
  /-- Per-slot ownership state array (`size = slotCount`). -/
  states     : Array BufferState
  /-- Stack of currently free slot indices available for `alloc`. -/
  freeList   : List UInt32
  /-- True once registered with the kernel via `IORING_REGISTER_BUFFERS`. -/
  registered : Bool := false
  deriving Repr

namespace RegionState

def init (slotCount : Nat) (slotSize : UInt32) (registered : Bool := false) : RegionState :=
  { slotCount  := slotCount
    slotSize   := slotSize
    states     := Array.replicate slotCount .free
    freeList   := (List.range slotCount).map UInt32.ofNat
    registered := registered }

def stateOf (rs : RegionState) (s : SlotId) : Option BufferState :=
  rs.states[s.index.toNat]?

/-- Count of slots currently owned by the kernel (`kernelInFlight` or `cancelling`). -/
def inFlightCount (rs : RegionState) : Nat :=
  rs.states.foldl (fun acc st =>
    match st with
    | .kernelInFlight _ | .cancelling _ => acc + 1
    | _ => acc) 0

/-- Count of slots currently free. -/
def freeCount (rs : RegionState) : Nat := rs.freeList.length

/-- Check out a free slot (`free → userOwned`). -/
def alloc (rs : RegionState) : Option (SlotId × RegionState) :=
  match rs.freeList with
  | [] => none
  | idx :: rest =>
    if h : idx.toNat < rs.states.size then
      some (⟨idx⟩, { rs with
        states   := rs.states.set idx.toNat .userOwned
        freeList := rest })
    else
      none

/-- Hand slot ownership to the kernel upon SQE submission (`userOwned → kernelInFlight tok`). -/
def markInFlight (rs : RegionState) (s : SlotId) (tok : UInt64) : Except String RegionState :=
  if h : s.index.toNat < rs.states.size then
    match rs.states[s.index.toNat] with
    | .userOwned =>
      .ok { rs with states := rs.states.set s.index.toNat (.kernelInFlight tok) }
    | st =>
      .error s!"RegionState.markInFlight: slot {s.index} is {repr st}, expected userOwned"
  else
    .error s!"RegionState.markInFlight: slot {s.index} out of bounds (count={rs.slotCount})"

/-- Record an async cancellation request (`kernelInFlight tok → cancelling tok`).
    NOTE: Does NOT restore `userOwned`; caller must still wait for the original CQE! -/
def markCancelling (rs : RegionState) (s : SlotId) (tok : UInt64) : Except String RegionState :=
  if h : s.index.toNat < rs.states.size then
    match rs.states[s.index.toNat] with
    | .kernelInFlight t =>
      if t == tok then
        .ok { rs with states := rs.states.set s.index.toNat (.cancelling tok) }
      else
        .error s!"RegionState.markCancelling: slot {s.index} token mismatch ({t} != {tok})"
    | st =>
      .error s!"RegionState.markCancelling: slot {s.index} is {repr st}, expected kernelInFlight"
  else
    .error s!"RegionState.markCancelling: slot {s.index} out of bounds"

/-- Reclaim slot ownership from kernel after reaping the matching CQE
    (`kernelInFlight tok | cancelling tok → userOwned`). -/
def reclaimFromKernel (rs : RegionState) (s : SlotId) (tok : UInt64) : Except String RegionState :=
  if h : s.index.toNat < rs.states.size then
    match rs.states[s.index.toNat] with
    | .kernelInFlight t | .cancelling t =>
      if t == tok then
        .ok { rs with states := rs.states.set s.index.toNat .userOwned }
      else
        .error s!"RegionState.reclaimFromKernel: slot {s.index} token mismatch ({t} != {tok})"
    | st =>
      .error s!"RegionState.reclaimFromKernel: slot {s.index} is {repr st}, expected in-flight/cancelling"
  else
    .error s!"RegionState.reclaimFromKernel: slot {s.index} out of bounds"

/-- Return a user-owned slot back to the free list (`userOwned → free`). -/
def release (rs : RegionState) (s : SlotId) : Except String RegionState :=
  if h : s.index.toNat < rs.states.size then
    match rs.states[s.index.toNat] with
    | .userOwned =>
      .ok { rs with
        states   := rs.states.set s.index.toNat .free
        freeList := s.index :: rs.freeList }
    | st =>
      .error s!"RegionState.release: slot {s.index} is {repr st}, expected userOwned"
  else
    .error s!"RegionState.release: slot {s.index} out of bounds"

/-- Verify userspace holds exclusive access to `s` before reading or writing bytes. -/
def checkUserOwned (rs : RegionState) (s : SlotId) : Except String Unit :=
  match rs.stateOf s with
  | some .userOwned => .ok ()
  | some st => .error s!"Region access denied: slot {s.index} is {repr st} (not userOwned)"
  | none    => .error s!"Region access denied: slot {s.index} out of bounds"

end RegionState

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
