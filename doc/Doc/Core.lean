import VersoManual
import Uring.Region
import Uring.Core

open Verso.Genre Manual
open Uring

set_option pp.rawOnError true

#doc (Manual) "Pinned Fixed Buffers and the Core Engine" =>

%%%
shortTitle := "Region & CoreEngine"
%%%

Lean 4's runtime uses Perceus-style reference counting with in-place reuse (`lean_is_exclusive`).
Handing a raw `ByteArray` pointer directly to asynchronous kernel DMA risks use-after-free or
silent mutation of shared values. Milestone M1 addresses this with an explicit page-aligned
fixed-buffer slab (`RegionPool`) registered via `IORING_REGISTER_BUFFERS`, coupled with a
generational `InFlightTable` and typed `CoreEngine`.

# Buffer ownership state machine (`Uring/Region.lean`)

Every pinned buffer slot follows a strict ownership lifecycle:

`free → userOwned → kernelInFlight tok (→ cancelling tok) → userOwned → free`

Userspace `readBytes` and `writeBytes` are permitted *only* in `userOwned`. Submitting an
`IORING_OP_ASYNC_CANCEL` moves a slot to `cancelling`, keeping it inaccessible to userspace until
the original operation's CQE has actually drained from the CQ ring.

{docstring BufferState}

{docstring SlotId}

{docstring RegionState}

{docstring RegionState.alloc}

{docstring RegionState.markInFlight}

{docstring RegionState.markCancelling}

{docstring RegionState.reclaimFromKernel}

{docstring RegionState.release}

{docstring RegionState.checkUserOwned}

{docstring RegionPool}

# Typed operations and generational `InFlightTable` (`Uring/Core.lean`)

`CoreOp` encodes all supported SQE operations—including `openat`, `timeout`, `linkTimeout`,
multishot `accept`, and buffer-select `recv`—into 64-byte `RawSqe` descriptors. `InFlightTable`
maps active 64-bit generational `user_data` tokens to their metadata, supporting non-destructive
`peek` for `IORING_CQE_F_MORE` multishot streams and rejecting any stale, out-of-bounds, or
duplicate final completion token (ABA prevention).

{docstring CoreOp}

{docstring CoreOp.toRawSqe}

{docstring InFlightEntry}

{docstring InFlightTable}

{docstring InFlightTable.insert}

{docstring InFlightTable.peek}

{docstring InFlightTable.markCancelling}

{docstring InFlightTable.complete}

# The generic `CoreEngine`

`CoreEngine` combines `RingState` with `InFlightTable` over any `[Monad m] [RingMem m]` backend
and enforces CQ admission control (`inFlight < cqGeometry.cap`) to avoid CQ overflow in normal
operation.

{docstring CompletedOp}

{docstring CoreEngine}

{docstring CoreEngine.submitOp}

{docstring CoreEngine.submitCancel}

{docstring CoreEngine.flush}

{docstring CoreEngine.reapOne}

{docstring CoreEngine.reapAll}
