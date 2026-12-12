/-
  Uring/RegionState.lean

  Pure ownership state machine for the pinned fixed-buffer slab allocator (`RegionState`),
  strictly separated from `Uring/FFI.lean` (`@[extern]` / `IO`) so all formal specifications
  and proofs (`Uring/Spec/*`) remain 100% pure over `Init`:

    free ──(alloc)──▶ userOwned ──(markInFlight)──▶ kernelInFlight tok
                         ▲                                 │
                         │                        (markCancelling)
                         │                                 ▼
                         └──────(reclaimFromKernel)─── cancelling tok
-/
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

/-- Convert a `SlotId` to the 16-bit fixed-buffer index passed in `RawSqe.bufferIndex`. -/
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

/-- Initialize a fresh `slotCount × slotSize` buffer slab with all slots `.free`. -/
def init (slotCount : Nat) (slotSize : UInt32) (registered : Bool := false) : RegionState :=
  { slotCount  := slotCount
    slotSize   := slotSize
    states     := Array.replicate slotCount .free
    freeList   := (List.range slotCount).map UInt32.ofNat
    registered := registered }

/-- Query the current ownership `BufferState` of slot `s` (or `none` if out of bounds). -/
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

end Uring
