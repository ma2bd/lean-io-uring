/-
  Uring/FFI.lean

  Lean 4 bindings to the minimal C shim (`c/uring_shim.c`) and the Linux
  `RingMem` instance backed by real `mmap`'d kernel `io_uring` rings.
-/
import Uring.ABI
import Uring.RingMem

namespace Uring

private opaque RawRingPointed : NonemptyType

/-- Opaque handle wrapping the C `raw_ring_t` external object. -/
def RawRing : Type := RawRingPointed.type

instance : Nonempty RawRing := RawRingPointed.property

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
  (bufIndex : UInt16) : BaseIO Unit

@[extern "lean_uring_cqe_user_data"]
opaque cqeUserData (ring : @& RawRing) (slotIdx : UInt32) : BaseIO UInt64

@[extern "lean_uring_cqe_res_bits"]
opaque cqeResBits (ring : @& RawRing) (slotIdx : UInt32) : BaseIO UInt32

@[extern "lean_uring_cqe_flags"]
opaque cqeFlags (ring : @& RawRing) (slotIdx : UInt32) : BaseIO UInt32

@[extern "lean_uring_enter"]
opaque enter (ring : @& RawRing) (toSubmit minComplete flags : UInt32) : IO UInt32

end RawRing

/-- Validated Linux `io_uring` handle pairing `RawRing` with verified `RingGeom`. -/
structure LinuxRing where
  raw      : RawRing
  sqGeom   : RingGeom
  cqGeom   : RingGeom
  features : UInt32
  noSqArr  : Bool

namespace LinuxRing

def openRing (entries : UInt32) (flags : UInt32 := 0) : IO LinuxRing := do
  let raw ← RawRing.setup entries flags
  let sqE ← RawRing.sqEntries raw
  let cqE ← RawRing.cqEntries raw
  let feats ← RawRing.features raw
  let noArr ← RawRing.noSqArray raw
  let some sqG := RingGeom.ofEntries? sqE
    | do RawRing.close raw; throw (IO.userError s!"Unsupported sq_entries={sqE}")
  let some cqG := RingGeom.ofEntries? cqE
    | do RawRing.close raw; throw (IO.userError s!"Unsupported cq_entries={cqE}")
  return { raw := raw, sqGeom := sqG, cqGeom := cqG, features := feats, noSqArr := noArr }

def close (r : LinuxRing) : BaseIO Unit :=
  RawRing.close r.raw

end LinuxRing

abbrev LinuxM := ReaderT LinuxRing IO

instance : RingMem LinuxM where
  sqGeom := return (← read).sqGeom
  cqGeom := return (← read).cqGeom
  loadSqHeadAcquire := do RawRing.loadSqHeadAcquire (← read).raw
  storeSqTailRelease v := do RawRing.storeSqTailRelease (← read).raw v
  loadSqFlagsAcquire := do RawRing.loadSqFlagsAcquire (← read).raw
  loadCqTailAcquire := do RawRing.loadCqTailAcquire (← read).raw
  storeCqHeadRelease v := do RawRing.storeCqHeadRelease (← read).raw v
  writeSqe slotIdx sqe := do
    RawRing.writeSqeRaw (← read).raw slotIdx
      sqe.opcode sqe.flags sqe.ioprio sqe.fd.toUInt32
      sqe.off sqe.addr sqe.len sqe.opFlags sqe.userData sqe.bufIndex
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
