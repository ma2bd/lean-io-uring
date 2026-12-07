import VersoManual

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Milestones and Roadmap" =>

%%%
shortTitle := "Roadmap"
%%%

This chapter tracks progress across the project's five milestones.

# Completed milestones

: *M0 — Skeleton & ABI* (`c1284b1`)

  Lake project, `RingGeom`, 64B `RawSqe` / 16B `RawCqe`, `RingMem`, pure simulator (`FIFO` /
  `LIFO` / CQ overflow), minimal C shim (`IORING_SETUP_NO_SQARRAY` + `IORING_FEAT_NODROP`),
  `c/abi_check.c`, and 1,000-NOP wrap-around tests passing on Linux 7.0 `aarch64`.

: *M4a — Core Mechanized Verification T1–T4* (`93077cf`)

  Idealized multiset specification (`Abstract.lean`), modular 32-bit wrap-around lemmas
  (`Modular.lean`), weak-memory Release-Acquire view LTS + relaxed-fence bug counterexample
  (`RAView.lean`), and zero-`sorry` proofs of *T1–T4* (`Proofs.lean`) in pure Lean 4.

: *M1 — Core Ring, Pinned Buffers, and Opcodes* (`4bb7f27`)

  Page-aligned `RegionPool` with `IORING_REGISTER_BUFFERS` and runtime ownership enforcement,
  generational `InFlightTable` (ABA prevention), `CoreEngine`, and end-to-end Linux tests for
  `read`, `write`, `readFixed`, `writeFixed`, `accept`, `recv`, `send`, `close`, and
  `asyncCancel`.

: *M2 — Runtime and Eio-inspired High-Level API* (`c27890c`)

  Single-domain cooperative fiber reactor (`Reactor` / `UringM`), structured concurrency and
  deterministic drain scopes (`Switch`), capability-typed handles (`File`, `Socket`, `Listener`),
  `Flow.Source` / `Flow.Sink` / zero-copy `Flow.copy` / pipelined `Flow.copyFileParallel`, and
  the `AsyncRing` (`IO.Promise` / `Task` + `eventfd`) bridge.

: *M3 — Demos and Benchmarks*

  Standalone `urcp` parallel file copy CLI (`examples/Urcp.lean`), single-domain async HTTP/1.1
  keep-alive server (`examples/HttpEcho.lean`), C `liburing` ceiling reference (`bench/urcp_c.c`),
  and reproducible benchmark harness (`bench/run_benchmarks.sh`): `6.06 GiB/s` buffered /
  `5.58 GiB/s` `O_DIRECT` (7.5× over QD=1, 80% of C `liburing`, 68.5× fewer syscalls) and
  `115.8k req/s` (`p99 = 324 µs`) on `wrk`.

# Upcoming milestones

: *M4b — Executable Bridge & T5 (Buffer Cancellation Safety)*

  Connect the executable `RingState` in `Uring/RingMem.lean` directly to `RAStep` via a weak-memory
  `RingMem` interpreter, and prove *T5*: after `Switch` cancellation completes, `InFlightTable` is
  empty and every `RegionState` slot has returned to `userOwned` / `free`.
