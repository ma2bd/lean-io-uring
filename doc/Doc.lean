import VersoManual

import Doc.ABI
import Doc.RingMem
import Doc.Core
import Doc.Runtime
import Doc.Benchmarks
import Doc.Spec
import Doc.Proofs
import Doc.Roadmap

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "A Verified `io_uring` I/O Subsystem for Lean 4" =>

%%%
shortTitle := "lean-io-uring"
%%%

This manual documents `lean-io-uring`: a post-POSIX asynchronous I/O subsystem for Lean 4 built
directly on Linux's shared-memory `io_uring` submission and completion queues, together with its
weak-memory formal specification and machine-checked proofs in pure Lean 4.

It describes the development *as it is*. Every Lean declaration referenced below is checked at
build time: rename or alter a definition or theorem and this manual stops compiling. Every
statement and description is pulled live from the source via `{docstring}` so prose and code
cannot drift apart. For the complete searchable symbol index of every module and declaration in
`Uring.*`, see the [doc-gen4 API reference](https://ma2bd.github.io/lean-io-uring/api/).

# Architectural principle

Rather than wrapping `liburing` as an opaque C library, the project splits cleanly across a
single monadic boundary (`RingMem`):

: `c/uring_shim.c` (minimal C TCB)

  Contains zero queue-management logic. It exposes only raw Linux syscalls (`io_uring_setup`,
  `io_uring_enter`, `io_uring_register`), `mmap`/`munmap` external classes, C11 `acquire`/`release`
  atomic index loads and stores, flat 64-byte SQE / 16-byte CQE slot accesses, and minimal POSIX
  file/pipe/socket setup helpers. Compile-time `_Static_assert` checks in `c/abi_check.c` pin
  every struct size, field offset, opcode, and `errno` value directly against `<linux/io_uring.h>`.

: `Uring` (Lean 4 ring engine & ownership pool)

  Implements the entire SPSC ring state machine, power-of-two modular index arithmetic,
  generational `user_data` slab table (`InFlightTable`), pinned fixed-buffer arena ownership
  tracker (`RegionState` / `RegionPool`), and an adversarial in-memory kernel simulator (`SimWorld`)
  that runs the exact same ring protocol deterministically on any OS.

: `Uring.Spec` (formal semantics & mechanized proofs)

  100% pure Lean 4 (zero Mathlib, zero external SMT solvers). Models the two-ring User/Kernel
  protocol, the third Provided Buffer Ring SPSC queue, `SQPOLL` Dekker wakeup synchronization,
  and `Switch` structured concurrency scopes—proving theorems *T1–T12* (32-bit wrap-around safety,
  disjoint slot ownership, release-acquire visibility with relaxed-fence counterexamples,
  exact-once submission conservation, pinned buffer cancellation / slot partition conservation /
  generational ABA rejection, bounded drain liveness, 1-to-many multishot `IORING_CQE_F_MORE`
  streams, linked SQE `-ECANCELED` cascades, provided buffer ring weak-memory safety, `SQPOLL`
  no-lost-wakeup Dekker exclusion with an unfenced counterexample, and `Switch` exit / LIFO
  cleanup soundness) plus executable `RingState` and `CoreEngine` refinement.

# What the build enforces

Three invariants hold of every milestone commit:

* Nothing is `sorry`ed.
* `lake build` compiles with zero warnings across both Lean and C (`-Wall -Wextra -std=c11`).
* `lake env lean Audit.lean` walks the compiled `Uring` environment and verifies zero `sorryAx` /
  `Lean.ofReduceBool` anywhere, and that every declaration in `Uring.Spec.*` depends only on
  `propext`, `Classical.choice`, and `Quot.sound`.

{include 0 Doc.ABI}

{include 0 Doc.RingMem}

{include 0 Doc.Core}

{include 0 Doc.Runtime}

{include 0 Doc.Benchmarks}

{include 0 Doc.Spec}

{include 0 Doc.Proofs}

{include 0 Doc.Roadmap}
