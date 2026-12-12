import VersoManual

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Milestones and Roadmap" =>

%%%
shortTitle := "Roadmap"
%%%

All milestones (`M0`–`M13`) are complete, verified on Linux `7.0.0` (`aarch64`),
and audited with zero `sorry`s and zero warnings (`weak.warningAsError = true`).

# Completed milestones

: *M0 — Skeleton & ABI* (`c1284b1`)

  Lake project, `RingGeometry`, 64B `RawSqe` / 16B `RawCqe`, `RingMem`, pure simulator (`FIFO` /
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

: *M3 — Demos and Benchmarks* (`f5a2a4a`)

  Standalone `urcp` parallel file copy CLI (`examples/Urcp.lean`), single-domain async HTTP/1.1
  keep-alive server (`examples/HttpEcho.lean`), C `liburing` ceiling reference (`bench/urcp_c.c`),
  and reproducible benchmark harness (`bench/run_benchmarks.sh`): `6.06 GiB/s` buffered /
  `5.58 GiB/s` `O_DIRECT` (7.5× over QD=1, 80% of C `liburing`, 68.5× fewer syscalls) and
  `115.8k req/s` (`p99 = 324 µs`) on `wrk`.

: *M4b — Executable Bridge & T5* (`94618e3`)

  Proved *T5a–T5f* (`Ownership.lean`) directly against `RegionState` and `InFlightTable` (DMA
  race exclusion, cancellation drain preservation, exact-token reclamation, safe teardown gate,
  and generational ABA rejection) and proved executable refinement (`ExecBridge.lean`) directly
  on `RingState.init`, `RingState.tryPushSqe`, and `RingState.tryPopCqe`.

: *M5 — Post-POSIX Metadata, Fixed Files, and Linked Timeouts* (`5d3aa1a`)

  Added `IORING_OP_OPENAT` (`File.openReadAsync` / `openWriteAsync`), `IORING_REGISTER_FILES` +
  `IOSQE_FIXED_FILE`, `IORING_OP_TIMEOUT` (`UringM.sleepMs`), and `IOSQE_IO_LINK` +
  `IORING_OP_LINK_TIMEOUT` (`UringM.submitWithTimeout`). Eliminated all `2,000` user `openat`
  syscalls on the 1,000-file `urcp --many` benchmark (6,000 file ops in 121 `io_uring_enter`s).

: *M6 — Multishot Accept, Provided Buffer Rings, `SQPOLL`, & Multi-Core `SO_REUSEPORT`* (`9e755b5`)

  Added `IORING_ACCEPT_MULTISHOT` + `IORING_CQE_F_MORE` (`InFlightTable.peek`,
  `Listener.acceptMultishot`), kernel-managed provided buffer rings (`IORING_REGISTER_PBUF_RING` +
  `IOSQE_BUFFER_SELECT`, `BufferRing`), `IORING_SETUP_SQPOLL` (`IORING_SQ_NEED_WAKEUP`), and
  thread-per-core `SO_REUSEPORT` scaling (`--workers=4 --multishot` reached `493,136 req/s`,
  `p50 = 258 µs`, `p99 = 384 µs`).

: *M7 — Deepened Verification (`T5g`, `T7`, `T8`, `T9`, & `CoreEngine` Refinement)* (`6c33fb5`)

  Proved global slot partition conservation (`T5g`), bounded drain termination (`T7`), 1-to-many
  multishot `IORING_CQE_F_MORE` stream safety (`T8a`/`T8b`), linked SQE `-ECANCELED` cascades
  (`T9a`/`T9b`), executable `RingState.submitAndWait` refinement, and coupled `CoreEngine`
  (`submitOp`/`flush`/`reapOne`) refinement.

: *M8 — Zero-Warning Build & Verso Manual Hygiene* (`39d90c3`)

  Enforced `weak.warningAsError = true` across the root package and sibling `doc/` package and
  `weak.verso.docstring.allowMissing = false` in Verso so every referenced declaration, structure
  field, and constructor has verified live documentation.

: *M9 — Continuous Integration & GitHub Pages* (`145af90`)

  Added `.github/workflows/ci.yml` automating `c/abi_check.c`, zero-warning Lean builds, the
  full Linux `io_uring` test suite, `Audit.lean` pure-axiom checking, and Verso HTML manual
  rendering and deployment to GitHub Pages.

: *M10 — CI Caching, Reservoir Packaging & `v0.1.0`* (`5e49abf`)

  Added dual MIT/Apache-2.0 licensing, Reservoir metadata (`io-uring`), `doc/.lake` CI caching,
  `lake test` driver, and Node 24 Actions.

: *M11 — Upstream `Std.Async` Adapter & Head-to-Head `libuv` Benchmark* (`44ca664`)

  Added `Std.Async` (`submitAsync`, `submitCheckedAsync`, `Selector`) interoperability over
  `AsyncRing` and benchmarked `http_echo` head-to-head against Lean 4.36's upstream
  `Std.Async.TCP` (`libuv`): `3.18×` faster single-core (`113k` vs `35.7k req/s`) and `8.45×`
  faster multi-core (`486k` vs `57.6k req/s`).

: *M12 — Multishot `recv`, Direct Descriptors, `SEND_ZC`, `SPLICE`, & Async FS* (`6415cb6`)

  Added `IORING_RECV_MULTISHOT` + `BufferRing` in `http_echo` (`176.2k req/s` single-worker,
  `494.6k req/s` 4-worker — `4.94×` and `8.59×` faster than `libuv`), direct descriptors
  (`IORING_FILE_INDEX_ALLOC`), zero-copy `IORING_OP_SEND_ZC` (`IORING_CQE_F_NOTIF`),
  `IORING_OP_SPLICE`, and async `fsync`/`statx`/`mkdirat`/`renameat`/`unlinkat`/`rmdir`.

: *M13 — Paper-Worthy Formal Verification (`T10`, `T11`, `T12`)*

  Mechanized weak-memory verification of the third SPSC Provided Buffer Ring (`T10a–T10d`,
  including a relaxed-tail counterexample), Dekker store-load `SQPOLL` lost-wakeup safety and
  unfenced counterexample (`T11a–T11b`), and `Switch` structured concurrency exit, LIFO cleanup,
  and bounded drain termination (`T12a–T12c`)—all in 100% pure Lean 4 (`911` `Uring.Spec`
  declarations audited against `[propext, Classical.choice, Quot.sound]`).
