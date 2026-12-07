/-
  Uring/ABI.lean

  Linux io_uring binary interface models, power-of-two ring geometry,
  opcode definitions, and 64B SQE / 16B CQE structures.
  Verified at compile time against <linux/io_uring.h> by c/abi_check.c.
-/

namespace Uring

/-- Power-of-two ring geometry (`cap = 2^log2Cap`, `1 ≤ log2Cap ≤ 15`, i.e. 2..32768). -/
structure RingGeom where
  log2Cap : Nat
  hMin    : 1 ≤ log2Cap
  hMax    : log2Cap ≤ 15
  deriving Repr, DecidableEq

namespace RingGeom

def cap (g : RingGeom) : Nat := 1 <<< g.log2Cap

def maskNat (g : RingGeom) : Nat := g.cap - 1

def mask (g : RingGeom) : UInt32 := UInt32.ofNat g.maskNat

theorem cap_pos (g : RingGeom) : 0 < g.cap := by
  unfold cap
  have h : 1 <<< g.log2Cap = 2 ^ g.log2Cap := by
    simp [Nat.shiftLeft_eq]
  rw [h]
  exact Nat.two_pow_pos g.log2Cap

theorem cap_le_max (g : RingGeom) : g.cap ≤ 32768 := by
  unfold cap
  have h : 1 <<< g.log2Cap = 2 ^ g.log2Cap := by simp [Nat.shiftLeft_eq]
  rw [h]
  have hle : 2 ^ g.log2Cap ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) g.hMax
  exact Nat.le_trans hle (by decide)

theorem mask_toNat (g : RingGeom) : g.mask.toNat = g.cap - 1 := by
  unfold mask maskNat
  have hcap : g.cap ≤ 32768 := g.cap_le_max
  have hlt : g.cap - 1 < UInt32.size := by
    have hsize : UInt32.size = 4294967296 := rfl
    omega
  simp [Nat.mod_eq_of_lt hlt]

/-- Bitwise index into `[0, cap)`. Proved in-bounds with zero `sorry`. -/
def slot (g : RingGeom) (idx : UInt32) : Fin g.cap :=
  ⟨(idx &&& g.mask).toNat, by
    have h1 : (idx &&& g.mask).toNat ≤ g.mask.toNat := by
      rw [UInt32.toNat_and]
      exact Nat.and_le_right
    rw [g.mask_toNat] at h1
    have hpos := g.cap_pos
    omega⟩

/-- Compute the number of live elements `(tail - head : UInt32).toNat`. -/
def liveCount (head tail : UInt32) : Nat := (tail - head).toNat

/-- Reconstruct a validated `RingGeom` from a kernel-reported power-of-two entry count. -/
def ofEntries? (entries : UInt32) : Option RingGeom :=
  let n := entries.toNat
  let rec find (k : Nat) : Option RingGeom :=
    if hMin : 1 ≤ k then
      if hMax : k ≤ 15 then
        if (1 <<< k) == n then
          some ⟨k, hMin, hMax⟩
        else
          find (k - 1)
      else
        none
    else
      none
  find 15

end RingGeom

/-- Supported subset of Linux `io_uring` opcodes (checked by `c/abi_check.c`). -/
inductive Opcode where
  | nop
  | readFixed
  | writeFixed
  | timeout
  | accept
  | asyncCancel
  | linkTimeout
  | openat
  | close
  | read
  | write
  | send
  | recv
  deriving Repr, DecidableEq

def Opcode.toUInt8 : Opcode → UInt8
  | .nop         => 0
  | .readFixed   => 4
  | .writeFixed  => 5
  | .timeout     => 11
  | .accept      => 13
  | .asyncCancel => 14
  | .linkTimeout => 15
  | .openat      => 18
  | .close       => 19
  | .read        => 22
  | .write       => 23
  | .send        => 26
  | .recv        => 27

/- SQE `flags` bits (`IOSQE_*`, checked by `c/abi_check.c`). -/
namespace SqeFlags
def none         : UInt8 := 0
def fixedFile    : UInt8 := 0x01  -- IOSQE_FIXED_FILE
def ioLink       : UInt8 := 0x04  -- IOSQE_IO_LINK
def bufferSelect : UInt8 := 0x20  -- IOSQE_BUFFER_SELECT
end SqeFlags

/- CQE `flags` bits (`IORING_CQE_F_*`, checked by `c/abi_check.c`). -/
namespace CqeFlags
def buffer      : UInt32 := 0x01  -- IORING_CQE_F_BUFFER
def more        : UInt32 := 0x02  -- IORING_CQE_F_MORE
def bufferShift : UInt32 := 16    -- IORING_CQE_BUFFER_SHIFT
end CqeFlags

/- Flags for `io_uring_setup` (`IORING_SETUP_*`). -/
namespace SetupFlags
def none   : UInt32 := 0
def sqpoll : UInt32 := 2 -- IORING_SETUP_SQPOLL
end SetupFlags

/- Flags for `IORING_OP_ACCEPT`. -/
namespace AcceptFlags
def none      : UInt32 := 0
def multishot : UInt32 := 1 -- IORING_ACCEPT_MULTISHOT
end AcceptFlags

/- Flags for `io_uring_enter`. -/
namespace EnterFlags
def none      : UInt32 := 0
def getEvents : UInt32 := 1  -- IORING_ENTER_GETEVENTS
def sqWakeup  : UInt32 := 2  -- IORING_ENTER_SQ_WAKEUP
end EnterFlags

/- Flags read from `sq_flags`. -/
namespace SqFlags
def needWakeup : UInt32 := 1 -- IORING_SQ_NEED_WAKEUP
def cqOverflow : UInt32 := 2 -- IORING_SQ_CQ_OVERFLOW
end SqFlags

/- Feature flags reported by `io_uring_setup`. -/
namespace FeatureFlags
def singleMmap : UInt32 := 1 -- IORING_FEAT_SINGLE_MMAP
def nodrop     : UInt32 := 2 -- IORING_FEAT_NODROP
end FeatureFlags

/- Standard Linux errno & `AT_FDCWD` constants (checked by `c/abi_check.c`). -/
namespace Errno
def eintr     : UInt32 := 4    -- EINTR
def eagain    : UInt32 := 11   -- EAGAIN
def etime     : UInt32 := 62   -- ETIME (normal expiry for IORING_OP_TIMEOUT)
def enobufs   : UInt32 := 105  -- ENOBUFS (provided buffer ring temporarily empty)
def ecanceled : UInt32 := 125  -- ECANCELED
end Errno

/-- Linux `AT_FDCWD` sentinel (`-100`) for `IORING_OP_OPENAT`. -/
def atFdcwd : Int32 := -100

/- Generational `user_data` packing: `(generation <<< 32) ||| slotIdx` prevents ABA collisions. -/
namespace UserData
def pack (gen slotIdx : UInt32) : UInt64 :=
  (gen.toUInt64 <<< 32) ||| slotIdx.toUInt64

def gen (ud : UInt64) : UInt32 := (ud >>> 32).toUInt32
def slotIdx (ud : UInt64) : UInt32 := ud.toUInt32
end UserData

/-- Logical model of the 64-byte `struct io_uring_sqe`. -/
structure RawSqe where
  opcode   : UInt8  := 0
  flags    : UInt8  := 0
  ioprio   : UInt16 := 0
  fd       : Int32  := -1
  off      : UInt64 := 0
  addr     : UInt64 := 0
  len      : UInt32 := 0
  opFlags  : UInt32 := 0
  userData : UInt64 := 0
  bufIndex : UInt16 := 0
  deriving Repr, DecidableEq, Inhabited

namespace RawSqe
def nop (userData : UInt64) : RawSqe :=
  { opcode := Opcode.nop.toUInt8, fd := -1, userData := userData }
end RawSqe

/-- Logical model of the 16-byte `struct io_uring_cqe`. -/
structure RawCqe where
  userData : UInt64 := 0
  res      : Int32  := 0
  flags    : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited

namespace RawCqe
def isOk (cqe : RawCqe) : Bool := cqe.res ≥ 0

def errno? (cqe : RawCqe) : Option UInt32 :=
  if cqe.res < 0 then
    some (-cqe.res).toUInt32
  else
    none

/-- True when `IORING_CQE_F_MORE` is set (multishot operation will produce further CQEs). -/
def hasMore (cqe : RawCqe) : Bool :=
  (cqe.flags &&& CqeFlags.more) != 0

/-- Extract the kernel-selected buffer ID when `IORING_CQE_F_BUFFER` is set. -/
def bufferId? (cqe : RawCqe) : Option UInt16 :=
  if (cqe.flags &&& CqeFlags.buffer) != 0 then
    some (cqe.flags >>> CqeFlags.bufferShift).toUInt16
  else
    none
end RawCqe

end Uring
