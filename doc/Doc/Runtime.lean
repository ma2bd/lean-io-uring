import VersoManual
import Uring.Runtime
import Uring.Flow
import Uring.Async

open Verso.Genre Manual
open Uring

set_option pp.rawOnError true

#doc (Manual) "Single-Domain Reactor, Structured Concurrency, and Flows" =>

%%%
shortTitle := "Runtime & Flow"
%%%

Milestone M2 hides the ring machinery behind three high-level abstractions inspired by OCaml's
`Eio` and bridged into Lean 4's native `Task` scheduler:

* `Uring/Runtime.lean` — a zero-lock, single-domain SPSC cooperative fiber reactor (`Reactor`),
  continuation-passing fiber monad (`UringM`), and structured concurrency scopes (`Switch`).
* `Uring/Flow.lean` — capability-typed resource handles (`File`, `Socket`, `Listener`),
  `Flow.Source` / `Flow.Sink` typeclasses, zero-copy `Flow.copy`, and pipelined
  `Flow.copyFileParallel`.
* `Uring/Async.lean` — `AsyncRing`, bridging `io_uring` into Lean 4's `IO.Promise` / `Task`
  scheduler via a dedicated SPSC reactor thread woken by Linux `eventfd`.

# Single-domain SPSC reactor (`Uring/Runtime.lean`)

`Reactor` owns one `LinuxRing` and one registered `RegionPool` exclusively on a single OS thread.
Runnable fibers enqueue SQEs without issuing syscalls; once the ready queue drains, a single
`io_uring_enter` flushes the whole batch and resumes all fibers whose CQEs arrived.

{docstring ReactorState}

{docstring Reactor}

{docstring UringM}

{docstring Reactor.run}

{docstring UringM.withSlot}

{docstring UringM.submitOp}

{docstring UringM.submitChecked}

{docstring UringM.sleepMs}

{docstring UringM.submitWithTimeout}

# Structured concurrency (`Switch`)

`Switch` ties the lifetime of forked child fibers, in-flight SQEs, and attached file/socket
capabilities to a lexical scope. Exiting `Switch.run`—whether normally or via an exception—
cancels active SQEs via `IORING_OP_ASYNC_CANCEL`, waits for every child fiber and pinned buffer
slot to drain, and runs registered cleanup hooks in LIFO order.

{docstring Switch}

{docstring Switch.run}

{docstring Switch.fork}

{docstring Switch.submitOp}

{docstring Switch.onRelease}

{docstring Switch.cancelAll}

# Capability handles and `Flow` (`Uring/Flow.lean`)

No raw integer file descriptors leak into user code: `File`, `Socket`, and `Listener` attach
themselves to a `Switch` upon creation and close asynchronously via `IORING_OP_CLOSE`.

{docstring File}

{docstring File.openRead}

{docstring File.openWrite}

{docstring File.openReadAsync}

{docstring File.openWriteAsync}

{docstring File.readFixedAt}

{docstring File.writeFixedAt}

{docstring File.fsync}

{docstring Socket}

{docstring Socket.sendZeroCopySlotRangeAll}

{docstring Listener}

{docstring Listener.acceptMultishot}

{docstring BufferRing}

{docstring BufferRing.create}

{docstring BufferRing.recvFrom}

{docstring BufferRing.recvMultishot}

{docstring BufferRing.recvMultishotCount}

{docstring FS.statxSize}

{docstring FS.mkdir}

{docstring FS.rename}

{docstring FS.unlink}

{docstring FS.rmdir}

{docstring Flow.Source}

{docstring Flow.Sink}

{docstring Flow.copy}

{docstring Flow.copyFileParallel}

# `Std.Async` (`IO.Promise` / `Task` / `Selector`) bridge (`Uring/Async.lean`)

For interoperability with Lean 4's multi-threaded `Task` scheduler and upstream `Std.Async`
combinators (`concurrently`, `race`, `Selectable.one`), `AsyncRing` runs a dedicated SPSC reactor
thread paired with a non-blocking Linux `eventfd`. Any Lean thread submits a `CoreOp` and receives
a native `IO.Promise`, `Task`, `Std.Async.Async`, or `Std.Async.Selector`.

{docstring AsyncRing}

{docstring AsyncRing.start}

{docstring AsyncRing.submitPromise}

{docstring AsyncRing.submitTask}

{docstring AsyncRing.submitAsync}

{docstring AsyncRing.submitCheckedAsync}

{docstring AsyncRing.selector}

{docstring AsyncRing.shutdown}
