import VersoManual
import Uring.ABI

open Verso.Genre Manual
open Uring

set_option pp.rawOnError true

#doc (Manual) "Ring Geometry and Binary Interface" =>

%%%
shortTitle := "ABI & Ring Geometry"
%%%

`Uring/ABI.lean` models the power-of-two ring geometry, the supported Linux `io_uring` opcodes,
generational `user_data` packing, and the 64-byte SQE / 16-byte CQE wire structures. Every
numeric constant and struct offset is pinned against `<linux/io_uring.h>` at C compile time by
`c/abi_check.c`.

# Power-of-two ring geometry

Linux `io_uring` allocates both the Submission Queue (SQ) and Completion Queue (CQ) with
power-of-two capacities `2^k` and exposes free-running `UInt32` head and tail indices that wrap
modulo `2^32`. Because `2^k` divides `2^32`, masking an index with `cap - 1` always lands in
`Fin cap`.

{docstring RingGeometry}

{docstring RingGeometry.cap}

{docstring RingGeometry.mask}

{docstring RingGeometry.slot}

{docstring RingGeometry.liveCount}

{docstring RingGeometry.ofEntries?}

# Opcodes and entry layouts

The opcode set covers the core file, socket, fixed-buffer, cancellation, metadata (`openat`),
timeout (`timeout`, `linkTimeout`), and multishot / provided-buffer operations (`read`, `write`,
`accept`, `recv`, `send`, `close`, `nop`, `readFixed`, `writeFixed`, `asyncCancel`, `openat`,
`timeout`, `linkTimeout`, and `recv` with `IOSQE_BUFFER_SELECT`).

{docstring Opcode}

{docstring RawSqe}

{docstring RawCqe}

{docstring RawCqe.hasMore}

{docstring RawCqe.isNotif}

{docstring RawCqe.bufferId?}

# Generational `user_data` tokens

Completions in `io_uring` arrive out of order. Rather than passing raw heap pointers into the
kernel (which would conflict with Lean 4's reference counting), every SQE carries a 64-bit
generational token packing a 32-bit slot index and a 32-bit generation counter.

{docstring UserData.pack}

{docstring UserData.generation}

{docstring UserData.slotIndex}
