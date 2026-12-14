/-
  Uring/ABI.lean

  Linux io_uring binary interface models, power-of-two ring geometry,
  opcode definitions, and 64B SQE / 16B CQE structures.
  Verified at compile time against <linux/io_uring.h> by c/abi_check.c.
-/

namespace Uring

/-- Power-of-two ring geometry (`cap = 2^log2Cap`, `1 ≤ log2Cap ≤ 15`, i.e. 2..32768). -/
structure RingGeometry where
  /-- Base-2 logarithm of the ring capacity. -/
  log2Cap : Nat
  /-- Lower bound guaranteeing at least 2 slots. -/
  hMin    : 1 ≤ log2Cap
  /-- Upper bound matching Linux's 32768-entry SQ limit. -/
  hMax    : log2Cap ≤ 15
  deriving Repr, DecidableEq

namespace RingGeometry

/-- Ring capacity `2^log2Cap`. -/
def cap (g : RingGeometry) : Nat := 1 <<< g.log2Cap

/-- Bitmask `cap - 1` as a natural number. -/
def maskNat (g : RingGeometry) : Nat := g.cap - 1

/-- Bitmask `cap - 1` as a 32-bit unsigned integer for index masking. -/
def mask (g : RingGeometry) : UInt32 := UInt32.ofNat g.maskNat

theorem cap_pos (g : RingGeometry) : 0 < g.cap := by
  unfold cap
  have h : 1 <<< g.log2Cap = 2 ^ g.log2Cap := by
    simp [Nat.shiftLeft_eq]
  rw [h]
  exact Nat.two_pow_pos g.log2Cap

theorem cap_le_max (g : RingGeometry) : g.cap ≤ 32768 := by
  unfold cap
  have h : 1 <<< g.log2Cap = 2 ^ g.log2Cap := by simp [Nat.shiftLeft_eq]
  rw [h]
  have hle : 2 ^ g.log2Cap ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) g.hMax
  exact Nat.le_trans hle (by decide)

theorem mask_toNat (g : RingGeometry) : g.mask.toNat = g.cap - 1 := by
  unfold mask maskNat
  have hcap : g.cap ≤ 32768 := g.cap_le_max
  have hlt : g.cap - 1 < UInt32.size := by
    have hsize : UInt32.size = 4294967296 := rfl
    omega
  simp [Nat.mod_eq_of_lt hlt]

/-- Bitwise index into `[0, cap)`. Proved in-bounds with zero `sorry`. -/
def slot (g : RingGeometry) (idx : UInt32) : Fin g.cap :=
  ⟨(idx &&& g.mask).toNat, by
    have h1 : (idx &&& g.mask).toNat ≤ g.mask.toNat := by
      rw [UInt32.toNat_and]
      exact Nat.and_le_right
    rw [g.mask_toNat] at h1
    have hpos := g.cap_pos
    omega⟩

/-- Compute the number of live elements `(tail - head : UInt32).toNat`. -/
def liveCount (head tail : UInt32) : Nat := (tail - head).toNat

/-- Reconstruct a validated `RingGeometry` from a kernel-reported power-of-two entry count. -/
def ofEntries? (entries : UInt32) : Option RingGeometry :=
  let n := entries.toNat
  let rec find (k : Nat) : Option RingGeometry :=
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

end RingGeometry

/-- Supported subset of Linux `io_uring` opcodes (checked by `c/abi_check.c`). -/
inductive Opcode where
  /-- `IORING_OP_NOP` (0): no-op for ring wakeup and testing. -/
  | nop
  /-- `IORING_OP_FSYNC` (3): asynchronous file data/metadata sync. -/
  | fsync
  /-- `IORING_OP_READ_FIXED` (4): zero-copy read into a registered buffer slot. -/
  | readFixed
  /-- `IORING_OP_WRITE_FIXED` (5): zero-copy write from a registered buffer slot. -/
  | writeFixed
  /-- `IORING_OP_TIMEOUT` (11): relative or absolute timer expiry (`-ETIME`). -/
  | timeout
  /-- `IORING_OP_ACCEPT` (13): single-shot or multishot TCP accept. -/
  | accept
  /-- `IORING_OP_ASYNC_CANCEL` (14): cancel an in-flight operation by `user_data` token. -/
  | asyncCancel
  /-- `IORING_OP_LINK_TIMEOUT` (15): deadline bound linked to a preceding `IOSQE_IO_LINK` SQE. -/
  | linkTimeout
  /-- `IORING_OP_CONNECT` (16): asynchronous non-blocking TCP/UDP socket connect. -/
  | connect
  /-- `IORING_OP_OPENAT` (18): asynchronous path open relative to `dirfd` (`AT_FDCWD`). -/
  | openat
  /-- `IORING_OP_CLOSE` (19): asynchronous file descriptor close (regular or direct). -/
  | close
  /-- `IORING_OP_STATX` (21): asynchronous extended file metadata query. -/
  | statx
  /-- `IORING_OP_READ` (22): vectored-free positional read into a raw address. -/
  | read
  /-- `IORING_OP_WRITE` (23): positional write from a raw address. -/
  | write
  /-- `IORING_OP_SEND` (26): socket send. -/
  | send
  /-- `IORING_OP_RECV` (27): socket receive (supports `IOSQE_BUFFER_SELECT` and multishot). -/
  | recv
  /-- `IORING_OP_SPLICE` (30): kernel-to-kernel zero-copy pipe/file/socket data transfer. -/
  | splice
  /-- `IORING_OP_SHUTDOWN` (34): asynchronous TCP/socket half-close or full shutdown. -/
  | shutdown
  /-- `IORING_OP_RENAMEAT` (35): asynchronous path rename. -/
  | renameat
  /-- `IORING_OP_UNLINKAT` (36): asynchronous file/directory unlink. -/
  | unlinkat
  /-- `IORING_OP_MKDIRAT` (37): asynchronous directory creation. -/
  | mkdirat
  /-- `IORING_OP_SEND_ZC` (47): zero-copy socket send with kernel DMA completion notification. -/
  | sendZc
  deriving Repr, DecidableEq

def Opcode.toUInt8 : Opcode → UInt8
  | .nop         => 0
  | .fsync       => 3
  | .readFixed   => 4
  | .writeFixed  => 5
  | .timeout     => 11
  | .accept      => 13
  | .asyncCancel => 14
  | .linkTimeout => 15
  | .connect     => 16
  | .openat      => 18
  | .close       => 19
  | .statx       => 21
  | .read        => 22
  | .write       => 23
  | .send        => 26
  | .recv        => 27
  | .splice      => 30
  | .shutdown    => 34
  | .renameat    => 35
  | .unlinkat    => 36
  | .mkdirat     => 37
  | .sendZc      => 47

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
def notif       : UInt32 := 0x08  -- IORING_CQE_F_NOTIF (SEND_ZC buffer release notification)
def bufferShift : UInt32 := 16    -- IORING_CQE_BUFFER_SHIFT
end CqeFlags

/- Flags for `io_uring_setup` (`IORING_SETUP_*`, checked by `c/abi_check.c`). -/
namespace SetupFlags
def none         : UInt32 := 0
def sqpoll       : UInt32 := 2      -- IORING_SETUP_SQPOLL
def singleIssuer : UInt32 := 0x1000 -- IORING_SETUP_SINGLE_ISSUER (Linux >= 6.0)
def deferTaskrun : UInt32 := 0x2000 -- IORING_SETUP_DEFER_TASKRUN (Linux >= 6.1)
end SetupFlags

/- Flags for `IORING_OP_ACCEPT`. -/
namespace AcceptFlags
def none      : UInt32 := 0
def multishot : UInt32 := 1 -- IORING_ACCEPT_MULTISHOT
end AcceptFlags

/- Flags for `IORING_OP_RECV` (`ioprio`). -/
namespace RecvFlags
def none      : UInt16 := 0
def multishot : UInt16 := 2 -- IORING_RECV_MULTISHOT
end RecvFlags

/- Flags for `IORING_OP_FSYNC` (`fsync_flags` / `opFlags`, checked by `c/abi_check.c`). -/
namespace FsyncFlags
def none     : UInt32 := 0
def datasync : UInt32 := 1 -- IORING_FSYNC_DATASYNC (fdatasync(2) semantics)
end FsyncFlags

/- Socket message flags for `IORING_OP_SEND` / `IORING_OP_SEND_ZC` / `IORING_OP_RECV` (`msg_flags`, checked by `c/abi_check.c`). -/
namespace MsgFlags
def none     : UInt32 := 0
def nosignal : UInt32 := 0x4000 -- MSG_NOSIGNAL (suppress SIGPIPE on closed peer)
end MsgFlags

/- Direction argument `how` for `IORING_OP_SHUTDOWN` (checked by `c/abi_check.c`). -/
namespace ShutdownHow
def rd   : UInt32 := 0 -- SHUT_RD
def wr   : UInt32 := 1 -- SHUT_WR (TCP FIN half-close)
def rdwr : UInt32 := 2 -- SHUT_RDWR
end ShutdownHow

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

/- Standard Linux errno & `AT_*` constants (checked by `c/abi_check.c`). -/
namespace Errno
def eperm        : UInt32 := 1    -- EPERM
def enoent       : UInt32 := 2    -- ENOENT
def eintr        : UInt32 := 4    -- EINTR
def eio          : UInt32 := 5    -- EIO
def ebadf        : UInt32 := 9    -- EBADF
def eagain       : UInt32 := 11   -- EAGAIN
def enomem       : UInt32 := 12   -- ENOMEM
def eacces       : UInt32 := 13   -- EACCES
def efault       : UInt32 := 14   -- EFAULT
def ebusy        : UInt32 := 16   -- EBUSY
def eexist       : UInt32 := 17   -- EEXIST
def einval       : UInt32 := 22   -- EINVAL
def emfile       : UInt32 := 24   -- EMFILE
def epipe        : UInt32 := 32   -- EPIPE
def etime        : UInt32 := 62   -- ETIME (normal expiry for IORING_OP_TIMEOUT)
def econnreset   : UInt32 := 104  -- ECONNRESET
def enobufs      : UInt32 := 105  -- ENOBUFS (provided buffer ring temporarily empty)
def etimedout    : UInt32 := 110  -- ETIMEDOUT
def econnrefused : UInt32 := 111  -- ECONNREFUSED
def ealready     : UInt32 := 114  -- EALREADY
def einprogress  : UInt32 := 115  -- EINPROGRESS
def ecanceled    : UInt32 := 125  -- ECANCELED

/-- Symbolic name for common Linux errno codes. -/
def name (e : UInt32) : String :=
  if e == eperm then "EPERM"
  else if e == enoent then "ENOENT"
  else if e == eintr then "EINTR"
  else if e == eio then "EIO"
  else if e == ebadf then "EBADF"
  else if e == eagain then "EAGAIN"
  else if e == enomem then "ENOMEM"
  else if e == eacces then "EACCES"
  else if e == efault then "EFAULT"
  else if e == ebusy then "EBUSY"
  else if e == eexist then "EEXIST"
  else if e == einval then "EINVAL"
  else if e == emfile then "EMFILE"
  else if e == epipe then "EPIPE"
  else if e == etime then "ETIME"
  else if e == econnreset then "ECONNRESET"
  else if e == enobufs then "ENOBUFS"
  else if e == etimedout then "ETIMEDOUT"
  else if e == econnrefused then "ECONNREFUSED"
  else if e == ealready then "EALREADY"
  else if e == einprogress then "EINPROGRESS"
  else if e == ecanceled then "ECANCELED"
  else s!"ERRNO_{e}"

end Errno

/-- Structured `io_uring` operation error preserving the kernel's numeric `errno` code. -/
structure UringError where
  /-- Operation context (e.g. `"io_uring"`, `"connect"`, `"read"`). -/
  op    : String
  /-- Positive Linux errno value (`-cqe.res`). -/
  errno : UInt32
  /-- Raw signed negative `cqe.res`. -/
  res   : Int32
  deriving Repr, DecidableEq

namespace UringError

private def prefixTag : String := "[uring errno="

/-- Format a `UringError` with a canonical machine-parseable prefix. -/
def format (e : UringError) : String :=
  s!"{prefixTag}{e.errno} ({Errno.name e.errno})] {e.op} failed (res={e.res})"

/-- Convert a `UringError` to a standard Lean `IO.Error`. -/
def toIOError (e : UringError) : IO.Error :=
  IO.userError e.format

/-- Construct an `IO.Error` directly from a failed CQE result `res < 0`. -/
def fromRes (op : String) (res : Int32) : IO.Error :=
  let errno := (0 - res).toUInt32
  (UringError.mk op errno res).toIOError

/-- Extract the numeric Linux `errno` from an `IO.Error` thrown by `lean-io-uring`, if present. -/
def errno? (e : IO.Error) : Option UInt32 :=
  let s := toString e
  match s.splitOn prefixTag with
  | _ :: rest :: _ =>
    let digits := (rest.takeWhile Char.isDigit).toString
    digits.toNat?.map UInt32.ofNat
  | _ => none

/-- Return `true` iff `e` is a `lean-io-uring` error carrying the exact Linux `errno`. -/
def isErrno (e : IO.Error) (target : UInt32) : Bool :=
  errno? e == some target

end UringError

/-- Linux `AT_FDCWD` sentinel (`-100`) for `IORING_OP_OPENAT`, `STATX`, `UNLINKAT`, `MKDIRAT`, `RENAMEAT`. -/
def atFdcwd : Int32 := -100

/-- Linux `IORING_FILE_INDEX_ALLOC` (`0xFFFFFFFF`): kernel auto-allocates a direct descriptor slot. -/
def fileIndexAlloc : UInt32 := 0xFFFFFFFF

/-- Linux `STATX_SIZE` mask (`0x200`) requesting `stx_size` in `struct statx`. -/
def statxSizeMask : UInt32 := 0x200

/-- Linux `AT_REMOVEDIR` flag (`0x200`) for removing a directory via `IORING_OP_UNLINKAT`. -/
def atRemoveDir : UInt32 := 0x200

/-- Linux `AT_EMPTY_PATH` flag (`0x1000`) allowing `IORING_OP_STATX` to query an open `fd` directly. -/
def atEmptyPath : UInt32 := 0x1000

/- Generational `user_data` packing: `(generation48 <<< 16) ||| slotIndex16` prevents ABA collisions
   for `2^48 - 1` reuses per slot (~1,130 years at 500k ops/s across 64 slots). -/
namespace UserData
/-- Bitmask for the 48-bit generational counter (`2^48 - 1`). -/
def genMask : UInt64 := 0x0000FFFFFFFFFFFF

/-- Upper bound `2^48` for the 48-bit generational counter. -/
def genLimit : Nat := 2 ^ 48

/-- Pack a 48-bit generation counter and 16-bit slot index into a 64-bit `user_data` token. -/
def pack (generation : UInt64) (slotIndex : UInt16) : UInt64 :=
  ((generation &&& genMask) <<< 16) ||| slotIndex.toUInt64

/-- Extract the upper 48-bit generation counter from a packed `user_data` token. -/
def generation (ud : UInt64) : UInt64 := ud >>> 16

/-- Extract the lower 16-bit slot index from a packed `user_data` token. -/
def slotIndex (ud : UInt64) : UInt16 := ud.toUInt16
end UserData

/-- Logical model of the 64-byte `struct io_uring_sqe`. -/
structure RawSqe where
  /-- Operation code (`IORING_OP_*`). -/
  opcode   : UInt8  := 0
  /-- Per-SQE flags (`IOSQE_*`, e.g., `IOSQE_IO_LINK`, `IOSQE_FIXED_FILE`, `IOSQE_BUFFER_SELECT`). -/
  flags    : UInt8  := 0
  /-- I/O priority or multishot accept flags (`IORING_ACCEPT_MULTISHOT`). -/
  ioprio   : UInt16 := 0
  /-- Target file descriptor or registered fixed-file slot index. -/
  fd       : Int32  := -1
  /-- File offset, timeout count, or auxiliary pointer field (`off` / `addr2`). -/
  off      : UInt64 := 0
  /-- Buffer address, path pointer, timespec pointer, or target cancel token (`addr`). -/
  addr     : UInt64 := 0
  /-- Byte length, mode bits, or timespec count (`len`). -/
  len      : UInt32 := 0
  /-- Operation-specific flags (`open_flags`, `rw_flags`, `msg_flags`, `timeout_flags`). -/
  opFlags  : UInt32 := 0
  /-- Opaque 64-bit generational completion token echoed back in the CQE. -/
  userData : UInt64 := 0
  /-- Registered fixed-buffer index (`IORING_REGISTER_BUFFERS`) or provided buffer group ID (`bgid`). -/
  bufferIndex : UInt16 := 0
  /-- Direct file table index (`file_index`, offset by +1, or `IORING_FILE_INDEX_ALLOC`) or `splice_fd_in`. -/
  fileIndex   : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited

namespace RawSqe
/-- Construct an `IORING_OP_NOP` SQE carrying `userData`. -/
def nop (userData : UInt64) : RawSqe :=
  { opcode := Opcode.nop.toUInt8, fd := -1, userData := userData }
end RawSqe

/-- Logical model of the 16-byte `struct io_uring_cqe`. -/
structure RawCqe where
  /-- Echoed 64-bit `user_data` token identifying the originating submission. -/
  userData : UInt64 := 0
  /-- Operation result: non-negative byte count / fd on success, or `-errno` on failure. -/
  res      : Int32  := 0
  /-- Completion flags (`IORING_CQE_F_BUFFER`, `IORING_CQE_F_MORE`, and encoded buffer ID). -/
  flags    : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited

namespace RawCqe
def isOk (cqe : RawCqe) : Bool := cqe.res ≥ 0

def errno? (cqe : RawCqe) : Option UInt32 :=
  if cqe.res < 0 then
    some (-cqe.res).toUInt32
  else
    none

/-- True when `IORING_CQE_F_MORE` is set (multishot operation or `SEND_ZC` will produce further CQEs). -/
def hasMore (cqe : RawCqe) : Bool :=
  (cqe.flags &&& CqeFlags.more) != 0

/-- True when `IORING_CQE_F_NOTIF` is set (`IORING_OP_SEND_ZC` buffer release notification). -/
def isNotif (cqe : RawCqe) : Bool :=
  (cqe.flags &&& CqeFlags.notif) != 0

/-- Extract the kernel-selected buffer ID when `IORING_CQE_F_BUFFER` is set. -/
def bufferId? (cqe : RawCqe) : Option UInt16 :=
  if (cqe.flags &&& CqeFlags.buffer) != 0 then
    some (cqe.flags >>> CqeFlags.bufferShift).toUInt16
  else
    none
end RawCqe

end Uring
