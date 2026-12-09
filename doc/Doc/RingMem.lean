import VersoManual
import Uring.RingMem
import Uring.Sim
import Uring.FFI

open Verso.Genre Manual
open Uring

set_option pp.rawOnError true

#doc (Manual) "The RingMem Boundary, Simulator, and Linux FFI" =>

%%%
shortTitle := "RingMem & Backends"
%%%

To keep the ring protocol reusable across real Linux hardware, deterministic testing, and formal
proofs, `Uring/RingMem.lean` factors out the minimal shared-memory and syscall primitives as a
monadic typeclass `RingMem`.

# The `RingMem` primitive interface

{docstring RingMem}

# Generic SPSC ring state machine

`RingState` caches the userspace view of both rings and implements batched SQE preparation
(`tryPushSqe`), release-publish + `io_uring_enter` (`submitAndWait`), and CQE reaping
(`tryPopCqe`) once for every backend implementing `RingMem`.

{docstring RingState}

{docstring RingState.init}

{docstring RingState.tryPushSqe}

{docstring RingState.submitAndWait}

{docstring RingState.tryPopCqe}

# Pure adversarial kernel simulator

`Uring/Sim.lean` implements `RingMem` over a pure state monad (`SimM`), supporting both `fifo`
and adversarial `lifo` completion reordering as well as kernel-side CQ overflow queuing
(`IORING_FEAT_NODROP`).

{docstring SimOrder}

{docstring SimWorld}

{docstring SimWorld.pushCqe}

{docstring SimWorld.flushOverflow}

{docstring SimWorld.kernelEnter}

# Linux FFI backend

`Uring/FFI.lean` binds `c/uring_shim.c` via Lean external classes (`RawRing`, `RawRegion`,
`RawBufferRing`). On Linux kernels ≥ 6.6 `LinuxRing.openRing` enables `IORING_SETUP_NO_SQARRAY`; on
older kernels it initializes the legacy `sq_array` to the static identity permutation so the
logical ring model is identical everywhere. Passing `sqpoll := true` enables kernel-side
`IORING_SETUP_SQPOLL` polling.

{docstring RawRing}

{docstring RawRegion}

{docstring RawBufferRing}

{docstring LinuxRing}

{docstring LinuxRing.openRing}
