/-
  Uring/Core.lean

  Typed `io_uring` operations (all 6 core opcodes + fixed-buffer + cancel + nop),
  generational `InFlightTable` (preventing ABA / stale `user_data` collisions),
  and the generic `CoreEngine` parameterized over `[Monad m] [RingMem m]`.
-/
import Uring.ABI
import Uring.RingMem
import Uring.Region

namespace Uring

/-- High-level typed descriptor of every supported `io_uring` SQE operation. -/
inductive CoreOp where
  /-- `IORING_OP_NOP`: no-op operation completing immediately with `res = 0`. -/
  | nop
  /-- `IORING_OP_READ`: positional read from `fd` into pinned memory address `addr`. -/
  | read        (fd : Int32) (addr : UInt64) (len : UInt32) (offset : UInt64)
  /-- `IORING_OP_WRITE`: positional write to `fd` from pinned memory address `addr`. -/
  | write       (fd : Int32) (addr : UInt64) (len : UInt32) (offset : UInt64)
  /-- `IORING_OP_READ_FIXED`: zero-copy read into registered fixed-buffer slot `bufIdx`. -/
  | readFixed   (fd : Int32) (bufIdx : UInt16) (addr : UInt64) (len : UInt32) (offset : UInt64)
  /-- `IORING_OP_WRITE_FIXED`: zero-copy write from registered fixed-buffer slot `bufIdx`. -/
  | writeFixed  (fd : Int32) (bufIdx : UInt16) (addr : UInt64) (len : UInt32) (offset : UInt64)
  /-- `IORING_OP_OPENAT`: asynchronous path open relative to `dirfd` (`AT_FDCWD`). -/
  | openat      (dirfd : Int32) (pathAddr : UInt64) (nativeFlags : UInt32) (mode : UInt32 := 0o644)
  /-- `IORING_OP_ACCEPT`: single-shot or multishot (`AcceptFlags.multishot`) TCP accept. -/
  | accept      (fd : Int32) (flags : UInt32 := 0) (ioprio : UInt16 := 0)
  /-- `IORING_OP_RECV`: socket receive into pinned memory address `addr`. -/
  | recv        (fd : Int32) (addr : UInt64) (len : UInt32) (flags : UInt32 := 0)
  /-- `IORING_OP_RECV` with `IOSQE_BUFFER_SELECT` selecting a buffer from provided group `bufGroup`. -/
  | recvBufferRing (fd : Int32) (bufGroup : UInt16) (len : UInt32 := 0) (flags : UInt32 := 0)
  /-- `IORING_OP_SEND`: socket send from pinned memory address `addr`. -/
  | send        (fd : Int32) (addr : UInt64) (len : UInt32) (flags : UInt32 := 0)
  /-- `IORING_OP_CLOSE`: asynchronous file descriptor close. -/
  | close       (fd : Int32)
  /-- `IORING_OP_ASYNC_CANCEL`: asynchronous cancellation targeting in-flight `targetToken`. -/
  | asyncCancel (targetToken : UInt64) (flags : UInt32 := 0)
  /-- `IORING_OP_TIMEOUT`: timer expiring after the relative `struct __kernel_timespec` at `tsAddr`. -/
  | timeout     (tsAddr : UInt64) (count : UInt64 := 0) (flags : UInt32 := 0)
  /-- `IORING_OP_LINK_TIMEOUT`: deadline linked to the immediately preceding `IOSQE_IO_LINK` SQE. -/
  | linkTimeout (tsAddr : UInt64) (flags : UInt32 := 0)
  deriving Repr, DecidableEq, Inhabited

/-- Encode a typed `CoreOp`, generational `userData`, and optional `IOSQE_*` flags into a 64B `RawSqe`. -/
def CoreOp.toRawSqe (op : CoreOp) (userData : UInt64) (sqeFlags : UInt8 := SqeFlags.none) : RawSqe :=
  match op with
  | .nop =>
    { opcode := Opcode.nop.toUInt8, flags := sqeFlags, fd := -1, userData := userData }
  | .read fd addr len offset =>
    { opcode := Opcode.read.toUInt8, flags := sqeFlags, fd := fd, addr := addr, len := len,
      off := offset, userData := userData }
  | .write fd addr len offset =>
    { opcode := Opcode.write.toUInt8, flags := sqeFlags, fd := fd, addr := addr, len := len,
      off := offset, userData := userData }
  | .readFixed fd bufIdx addr len offset =>
    { opcode := Opcode.readFixed.toUInt8, flags := sqeFlags, fd := fd, addr := addr, len := len,
      off := offset, bufferIndex := bufIdx, userData := userData }
  | .writeFixed fd bufIdx addr len offset =>
    { opcode := Opcode.writeFixed.toUInt8, flags := sqeFlags, fd := fd, addr := addr, len := len,
      off := offset, bufferIndex := bufIdx, userData := userData }
  | .openat dirfd pathAddr nativeFlags mode =>
    { opcode := Opcode.openat.toUInt8, flags := sqeFlags, fd := dirfd, addr := pathAddr,
      len := mode, opFlags := nativeFlags, userData := userData }
  | .accept fd flags ioprio =>
    { opcode := Opcode.accept.toUInt8, flags := sqeFlags, ioprio := ioprio, fd := fd,
      addr := 0, off := 0, opFlags := flags, userData := userData }
  | .recv fd addr len flags =>
    { opcode := Opcode.recv.toUInt8, flags := sqeFlags, fd := fd, addr := addr, len := len,
      opFlags := flags, userData := userData }
  | .recvBufferRing fd bufGroup len flags =>
    { opcode := Opcode.recv.toUInt8, flags := sqeFlags ||| SqeFlags.bufferSelect, fd := fd,
      addr := 0, len := len, opFlags := flags, bufferIndex := bufGroup, userData := userData }
  | .send fd addr len flags =>
    { opcode := Opcode.send.toUInt8, flags := sqeFlags, fd := fd, addr := addr, len := len,
      opFlags := flags, userData := userData }
  | .close fd =>
    { opcode := Opcode.close.toUInt8, flags := sqeFlags, fd := fd, userData := userData }
  | .asyncCancel targetToken flags =>
    { opcode := Opcode.asyncCancel.toUInt8, flags := sqeFlags, fd := -1, addr := targetToken,
      opFlags := flags, userData := userData }
  | .timeout tsAddr count flags =>
    { opcode := Opcode.timeout.toUInt8, flags := sqeFlags, fd := -1, addr := tsAddr,
      len := 1, off := count, opFlags := flags, userData := userData }
  | .linkTimeout tsAddr flags =>
    { opcode := Opcode.linkTimeout.toUInt8, flags := sqeFlags, fd := -1, addr := tsAddr,
      len := 1, off := 0, opFlags := flags, userData := userData }

/-- Metadata tracked for each in-flight submission in `InFlightTable`. -/
structure InFlightEntry (α : Type) where
  /-- Typed `CoreOp` that was submitted to the SQ ring. -/
  op         : CoreOp
  /-- Optional pinned `RegionPool` slot loaned to the kernel for this op. -/
  bufferSlot    : Option SlotId := none
  /-- True once `markCancelling` has been called for this in-flight operation. -/
  cancelling : Bool := false
  /-- Caller-attached continuation or completion metadata. -/
  payload    : α
  deriving Repr, Inhabited

/-- Single slot inside the generational slab table. -/
structure TableSlot (α : Type) where
  generation   : UInt32 := 1
  entry : Option (InFlightEntry α) := none
  deriving Repr

/--
  Generational slab table mapping 64-bit `user_data` tokens back to in-flight
  operations. Each reuse increments `generation` (wrapping past 0 → 1), ensuring any
  stale or duplicate completion token is immediately detected (ABA prevention).
-/
structure InFlightTable (α : Type) where
  /-- Fixed-size array of generational slab slots. -/
  slots    : Array (TableSlot α)
  /-- Stack of available slot indices ready for O(1) allocation. -/
  freeList : List UInt32
  /-- Number of currently active in-flight operations in the table. -/
  inFlight : Nat := 0
  deriving Repr

namespace InFlightTable

def init (capacity : Nat) : InFlightTable α :=
  { slots    := Array.replicate capacity {}
    freeList := (List.range capacity).map UInt32.ofNat
    inFlight := 0 }

def capacity (t : InFlightTable α) : Nat := t.slots.size

private def nextGen (g : UInt32) : UInt32 :=
  let g' := g + 1
  if g' == 0 then 1 else g'

/-- Allocate a fresh generational token and store `entry`. -/
def insert (t : InFlightTable α) (entry : InFlightEntry α) : Option (UInt64 × InFlightTable α) :=
  match t.freeList with
  | [] => none
  | idx :: rest =>
    if h : idx.toNat < t.slots.size then
      let oldSlot := t.slots[idx.toNat]
      let g := oldSlot.generation
      let tok := UserData.pack g idx
      let newSlot : TableSlot α := { generation := g, entry := some entry }
      some (tok, {
        slots    := t.slots.set idx.toNat newSlot
        freeList := rest
        inFlight := t.inFlight + 1
      })
    else
      none

/-- Lookup an active entry by generational token without removing it. -/
def lookup (t : InFlightTable α) (tok : UInt64) : Option (InFlightEntry α) :=
  let idx := (UserData.slotIndex tok).toNat
  let g := UserData.generation tok
  match t.slots[idx]? with
  | some slot =>
    if slot.generation == g then slot.entry else none
  | none => none

/-- Mark an in-flight entry as `cancelling` (keeps it occupied until its original CQE arrives). -/
def markCancelling (t : InFlightTable α) (tok : UInt64) : Except String (InFlightTable α) :=
  let idx := (UserData.slotIndex tok).toNat
  let g := UserData.generation tok
  if h : idx < t.slots.size then
    let slot := t.slots[idx]
    if slot.generation != g then
      .error s!"InFlightTable.markCancelling: stale generation for slot {idx}"
    else
      match slot.entry with
      | none => .error s!"InFlightTable.markCancelling: slot {idx} is empty"
      | some e =>
        .ok { t with slots := t.slots.set idx { slot with entry := some { e with cancelling := true } } }
  else
    .error s!"InFlightTable.markCancelling: slot {idx} out of bounds"

/-- Validate and read an active entry without retiring it (used for `IORING_CQE_F_MORE` multishot CQEs). -/
def peek (t : InFlightTable α) (tok : UInt64) : Except String (InFlightEntry α) :=
  let idx := (UserData.slotIndex tok).toNat
  let g := UserData.generation tok
  if h : idx < t.slots.size then
    let slot := t.slots[idx]
    if slot.generation != g then
      .error s!"InFlightTable.peek: generation mismatch at slot {idx} (got {g}, expected {slot.generation})"
    else
      match slot.entry with
      | none => .error s!"InFlightTable.peek: empty slot {idx}"
      | some e => .ok e
  else
    .error s!"InFlightTable.peek: slot {idx} out of bounds (cap={t.slots.size})"

/--
  Complete and remove an entry matching `tok`.
  Advances the slot's generation counter and returns the slot to `freeList`.
  Rejects any unknown, already-completed, or wrong-generation token.
-/
def complete (t : InFlightTable α) (tok : UInt64) : Except String (InFlightEntry α × InFlightTable α) :=
  let idx := (UserData.slotIndex tok).toNat
  let g := UserData.generation tok
  if h : idx < t.slots.size then
    let slot := t.slots[idx]
    if slot.generation != g then
      .error s!"InFlightTable.complete: generation mismatch at slot {idx} (got {g}, expected {slot.generation})"
    else
      match slot.entry with
      | none => .error s!"InFlightTable.complete: duplicate/empty completion at slot {idx}"
      | some e =>
        let cleared : TableSlot α := { generation := nextGen slot.generation, entry := none }
        .ok (e, {
          slots    := t.slots.set idx cleared
          freeList := UserData.slotIndex tok :: t.freeList
          inFlight := t.inFlight - 1
        })
  else
    .error s!"InFlightTable.complete: slot {idx} out of bounds (cap={t.slots.size})"

end InFlightTable

/-- Reaped completion record returned by `CoreEngine.reapOne` / `reapAll`. -/
structure CompletedOp (α : Type) where
  /-- Original 64-bit generational `user_data` token. -/
  token : UInt64
  /-- Raw 16-byte CQE returned by the kernel. -/
  cqe   : RawCqe
  /-- Matching `InFlightEntry` recovered from `InFlightTable`. -/
  entry : InFlightEntry α
  deriving Repr, Inhabited

/--
  Core SPSC ring engine combining `RingState` and generational `InFlightTable`,
  enforcing CQ admission control (`inFlight < cqGeometry.cap`) to avoid CQ overflow.
  Generic over any `[Monad m] [RingMem m]`.
-/
structure CoreEngine (α : Type) where
  /-- Userspace-local SQ/CQ cursor state machine. -/
  ring  : RingState
  /-- Generational slab table tracking active in-flight submissions. -/
  table : InFlightTable α
  deriving Repr

namespace CoreEngine

def init {m : Type → Type} [Monad m] [RingMem m] (tableCap? : Option Nat := none) :
    m (CoreEngine α) := do
  let r ← RingState.init
  let cap := tableCap?.getD r.cqGeometry.cap
  return { ring := r, table := InFlightTable.init cap }

def inFlightCount (eng : CoreEngine α) : Nat := eng.table.inFlight

/--
  Prepare and enqueue a typed `CoreOp` into the SQ ring (zero syscalls).
  Enforces admission control: returns `.error` if table is full or SQ has no free slot.
-/
def submitOp {m : Type → Type} [Monad m] [RingMem m]
    (eng : CoreEngine α) (op : CoreOp) (payload : α)
    (bufferSlot : Option SlotId := none) (sqeFlags : UInt8 := SqeFlags.none) :
    m (Except String (UInt64 × CoreEngine α)) := do
  if eng.table.inFlight ≥ eng.ring.cqGeometry.cap then
    return .error "CQ admission bound reached; reap completions before submitting more ops"
  let entry : InFlightEntry α := { op := op, bufferSlot := bufferSlot, payload := payload }
  match eng.table.insert entry with
  | none => return .error "InFlightTable full"
  | some (tok, table') =>
    let sqe := op.toRawSqe tok sqeFlags
    match ← eng.ring.tryPushSqe sqe with
    | none => return .error "SQ ring full; call flush before submitting more ops"
    | some ring' => return .ok (tok, { ring := ring', table := table' })

/--
  Enqueue an `IORING_OP_ASYNC_CANCEL` targeting an in-flight token `targetToken`.
  Marks `targetToken` as cancelling in `InFlightTable` while keeping its slot alive
  until its original CQE arrives.
-/
def submitCancel {m : Type → Type} [Monad m] [RingMem m]
    (eng : CoreEngine α) (targetToken : UInt64) (payload : α) :
    m (Except String (UInt64 × CoreEngine α)) := do
  match eng.table.markCancelling targetToken with
  | .error e => return .error e
  | .ok tableMarked =>
    let engMarked := { eng with table := tableMarked }
    engMarked.submitOp (.asyncCancel targetToken) payload none

/-- Publish prepared SQEs via `store_release(sq_tail)` and invoke `io_uring_enter`. -/
def flush {m : Type → Type} [Monad m] [RingMem m]
    (eng : CoreEngine α) (minComplete : UInt32 := 0) (sqpoll : Bool := false) :
    m (Except String (UInt32 × CoreEngine α)) := do
  match ← eng.ring.submitAndWait minComplete sqpoll with
  | .error e => return .error e
  | .ok (n, ring') => return .ok (n, { eng with ring := ring' })

/--
  Try to reap a single CQE and match it against `InFlightTable`.
  Respects `IORING_CQE_F_MORE`: if set (multishot operation), keeps the entry active
  in `InFlightTable` via `peek`; otherwise retires the token via `complete`.
-/
def reapOne {m : Type → Type} [Monad m] [RingMem m]
    (eng : CoreEngine α) : m (Except String (Option (CompletedOp α × CoreEngine α))) := do
  match ← eng.ring.tryPopCqe with
  | none => return .ok none
  | some (cqe, ring') =>
    if cqe.hasMore then
      match eng.table.peek cqe.userData with
      | .error e => return .error e
      | .ok entry =>
        return .ok (some ({ token := cqe.userData, cqe := cqe, entry := entry },
                          { ring := ring', table := eng.table }))
    else
      match eng.table.complete cqe.userData with
      | .error e => return .error e
      | .ok (entry, table') =>
        return .ok (some ({ token := cqe.userData, cqe := cqe, entry := entry },
                          { ring := ring', table := table' }))

/-- Drain all currently available CQEs in the CQ ring. -/
def reapAll {m : Type → Type} [Monad m] [RingMem m]
    (eng : CoreEngine α) : m (Except String (List (CompletedOp α) × CoreEngine α)) := do
  let mut cur := eng
  let mut acc : List (CompletedOp α) := []
  let mut fuel := eng.ring.cqGeometry.cap + 1
  while fuel > 0 do
    fuel := fuel - 1
    match ← cur.reapOne with
    | .error e => return .error e
    | .ok none => return .ok (acc.reverse, cur)
    | .ok (some (comp, cur')) =>
      acc := comp :: acc
      cur := cur'
  return .ok (acc.reverse, cur)

end CoreEngine

end Uring
