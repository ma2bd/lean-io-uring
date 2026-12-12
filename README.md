# `lean-io-uring`

A post-POSIX asynchronous I/O subsystem for Lean 4 backed directly by Linux's shared-memory
`io_uring` submission and completion queues, accompanied by a weak-memory Release-Acquire
specification and mechanized proofs in pure Lean 4.

Inspired by Anil Madhavapeddy's proposal,
[*An io_uring IO implementation for Lean*](https://anil.recoil.org/ideas/lean-io-uring-backend).

**Read the live documentation:**
- [Verso Manual](https://ma2bd.github.io/lean-io-uring/) (`doc/`) — guided architecture, benchmarks, weak-memory semantics, and `T1–T12` proof walkthrough, verified at build time via `{docstring}`.
- [API Reference (`doc-gen4`)](https://ma2bd.github.io/lean-io-uring/api/) — complete searchable symbol index for every module and declaration in `Uring.*`.

## Build & Test (Linux)

```sh
# 1. Verify C ABI offsets, sizes, opcodes, and errno constants against <linux/io_uring.h>
cc -Wall -Wextra -Werror -std=c11 c/abi_check.c -o /tmp/abi_check && /tmp/abi_check

# 2. Build library, C shim, proofs, tests, and demos (weak.warningAsError = true)
lake build uring_m0_test urcp http_echo http_echo_libuv

# 3. Run M0–M12 simulator and real Linux io_uring integration tests (26 tests)
lake test

# 4. Run the axiom audit (zero sorry/unsafe anywhere; Uring.Spec uses only propext/choice/Quot.sound)
lake env lean Audit.lean

# 5. Run reproducible benchmarks on local ext4 (urcp, O_DIRECT, strace, wrk HTTP echo)
./bench/run_benchmarks.sh
```

## Verso Manual (`doc/`)

`doc/` is a sibling Lake package (requiring `io-uring` by local path `".."` and Verso from
`github.com/ma2bd/verso` at `mb/keyboard-page-navigation-v4.36.0`), so the main library stays
completely dependency-free.

```sh
cd doc
lake build
rm -rf _out && ./.lake/build/bin/doc        # renders into _out/html-multi
```

Serve `_out/html-multi` over HTTP (so the search index loads):

```sh
# From Linux (inside the Lima VM):
cd doc && lake exe verso-serve _out/html-multi

# Or directly from macOS host (virtiofs-mounted workspace):
python3 -m http.server -d doc/_out/html-multi 8000
```

Then open <http://127.0.0.1:8000/>.

## Layout

| Path | Contents |
|---|---|
| `c/uring_shim.c` | Minimal trusted C shim: raw `io_uring_*` syscalls, `mmap`, C11 acquire/release atomics, pinned arena, POSIX fd/socket helpers |
| `c/abi_check.c` | Compile-time `_Static_assert` checks against `<linux/io_uring.h>` |
| `Uring/ABI.lean` | Power-of-two `RingGeometry`, opcodes, generational `UserData`, 64B `RawSqe`, 16B `RawCqe` |
| `Uring/RingMem.lean` | `RingMem` monadic boundary + generic SPSC `RingState` |
| `Uring/Sim.lean` | Pure kernel simulator (`FIFO`, adversarial `LIFO`, `IORING_FEAT_NODROP` CQ overflow) |
| `Uring/FFI.lean` | Lean FFI bindings (`RawRing`, `RawRegion`, `RawBufferRing`, `LinuxRing`, `IORING_SETUP_SQPOLL`, `SO_REUSEPORT`) |
| `Uring/Region.lean` | Pinned fixed-buffer `RegionState` / `RegionPool` ownership state machine |
| `Uring/Core.lean` | Typed `CoreOp` (incl. `openat`, `timeout`, `linkTimeout`, multishot `accept`, `recvBufferRing`), generational `InFlightTable` (`peek` + ABA prevention), `CoreEngine` |
| `Uring/Runtime.lean` | Single-domain SPSC cooperative `Reactor`, `UringM` (`sleepMs`, `submitWithTimeout`, multishot), structured concurrency `Switch` |
| `Uring/Flow.lean` | Eio-style `File` (incl. async `openat` & `fsync`), `Socket` (`sendZeroCopySlotRangeAll`), `Listener` (`acceptMultishot`), `BufferRing` (`recvMultishot`), `FS` (`statx`/`mkdir`/`rename`/`unlink`/`rmdir`), `Flow.copy`, `copyFileParallel` |
| `Uring/Async.lean` | `AsyncRing` multi-threaded `IO.Promise` / `Task` / `Std.Async` / `Selector` bridge via Linux `eventfd` |
| `Uring/Spec/` | Pure Lean 4 formal semantics (`Abstract`, `Modular`, `RAView`), proofs **T1–T12** (`Proofs`, `Ownership`, `Multishot`, `BufferRing`, `Sqpoll`, `Switch`), and executable `RingState` + `CoreEngine` refinement (`ExecBridge`) |
| `examples/` | Standalone demos: `urcp`, `http_echo` (`SO_REUSEPORT` + `--multishot` + `--multishot-recv`), and `http_echo_libuv` (Lean `Std.Async.TCP` baseline) |
| `bench/` | Reference C `liburing` ceiling (`urcp_c.c`) and reproducible benchmark harness (`run_benchmarks.sh`) |
| `Audit.lean` | Axiom checker across all `Uring.*` and `Uring.Spec.*` declarations |
| `doc/` | Sibling Verso manual package (`weak.warningAsError = true`, `allowMissing = false`) |
| `.github/workflows/ci.yml` | GitHub Actions CI (`abi_check`, Lean build, Linux `io_uring` tests, `Audit.lean`, Verso manual + GitHub Pages deploy) |

## Comparison with Anil Madhavapeddy's Proposal

This repository implements all five deliverables described in Anil Madhavapeddy's proposal,
[*An io_uring IO implementation for Lean*](https://anil.recoil.org/ideas/lean-io-uring-backend)
(ring/ABI model, concurrent weak-memory semantics, Lean runtime + Eio-style API, `urcp` /
`http_echo` demos and benchmarks, and the stretch goal of mechanized Lean 4 proofs), with a few
intentional architectural deviations:

| Area | Original Proposal | This Implementation | Rationale |
|---|---|---|---|
| **Ring logic boundary** | Wire `io_uring` via FFI (potentially wrapping `liburing`) | Zero `liburing` dependency. `c/uring_shim.c` exposes only raw syscalls, `mmap`, and C11 acquire/release atomics; the entire SPSC ring state machine lives in Lean over `RingMem` (`Uring/RingMem.lean`). | Runs the *exact same executable Lean code* on real Linux rings, on an adversarial pure simulator (`Uring/Sim.lean`), and in the executable refinement proofs (`Uring/Spec/ExecBridge.lean`), eliminating any C-to-Lean protocol gap. |
| **Verification stack** | Suggested exploring NUS's Veil (SMT-backed invariant checking) | **100% pure Lean 4** (zero Veil, zero Mathlib, zero external SMT solvers), checked by `Audit.lean` so `Uring.Spec.*` depends only on `[propext, Classical.choice, Quot.sound]`. | Zero external solver TCB, fast compilation, and direct integration between weak-memory LTS proofs (`T1–T4`), bit-level `user_data` packing (`T5e–T5f`), and executable `RingState` / `CoreEngine` refinement. |
| **Scope beyond the post** | Core 6 opcodes (`read`, `write`, `accept`, `recv`, `send`, `close`) + `T1–T4` | Added `IORING_OP_OPENAT`, `IORING_REGISTER_FILES` + direct descriptors (`IORING_FILE_INDEX_ALLOC`), `IORING_OP_TIMEOUT`, `IOSQE_IO_LINK` + `IORING_OP_LINK_TIMEOUT`, `IORING_ACCEPT_MULTISHOT` + `IORING_RECV_MULTISHOT` + `IORING_CQE_F_MORE`, `IORING_REGISTER_PBUF_RING` + `IOSQE_BUFFER_SELECT`, `IORING_OP_SEND_ZC` (`IORING_CQE_F_NOTIF`), `IORING_OP_SPLICE`, async `fsync`/`statx`/`mkdirat`/`renameat`/`unlinkat`, `IORING_SETUP_SQPOLL`, multi-core `SO_REUSEPORT`, `Std.Async` + `Selector` adapter, proofs **T5–T12**, a strict zero-warning Verso manual (`doc/`), and GitHub Actions CI. | Covers real-world post-POSIX metadata, cancellation drain, multishot 1-to-many streams, linked `-ECANCELED` cascades, provided buffer rings, `SQPOLL` Dekker wakeups, and `Switch` structured concurrency end-to-end. |
| **Remaining omission** | Mentioned a possible POSIX / `kqueue` fallback | Benchmarked head-to-head against blocking `IO.FS`, C `liburing`, and Lean 4.36's upstream `Std.Async.TCP` (`libuv`), without a macOS `kqueue` backend. | Keeps the runtime focused on Linux `io_uring`, with the deterministic simulator covering macOS development and testing. |

## Key Takeaways & Empirical Findings

1. **Empirical confirmation of the post-POSIX thesis on small files:**
   On 256 MiB files, `lean-io-uring` outperformed blocking `IO.FS` (`6.06 GiB/s` vs `4.69 GiB/s` buffered; `7.5×` speedup on `O_DIRECT` from `QD=1 → 64`), yet initially *lost* on `1,000 × 8 KiB` small files (`17.1 ms` vs `11.4 ms`) because `open()` was still a synchronous POSIX syscall (`2,000` `openat` syscalls in hot page cache). Moving file opening into the ring via `IORING_OP_OPENAT` eliminated all `2,000` user `openat` syscalls and collapsed `6,000` file operations into `121` `io_uring_enter` calls—confirming that partial POSIX/ring hybrids lose on metadata-heavy paths.

2. **A pure-Lean ring engine tracks C `liburing` closely and outperforms `libuv` (`Std.Async.TCP`) by 4.9×–8.6×:**
   Running the SPSC ring state machine, generational `InFlightTable`, and lock-free CPS cooperative reactor in Lean reached **`5.58 GiB/s`** vs **`6.99 GiB/s`** C `liburing` (~80%) on 256 MiB `O_DIRECT` with **68.5× fewer syscalls** than blocking Lean `IO.FS`. On HTTP/1.1 keep-alive (`wrk`), `--multishot --multishot-recv` reached **`176,230 req/s`** (`p50 = 170 µs`, `p99 = 260 µs`) on a single core (**4.94×** faster than Lean 4.36's upstream `Std.Async.TCP` / `libuv` at `35,675 req/s`) and **`494,570 req/s`** (`p50 = 225 µs`, `p99 = 424 µs`) across 4 `SO_REUSEPORT` workers (**8.59×** faster than `libuv` at `57,562 req/s`).

3. **Perceus RC + async DMA + cancellation requires an explicit ownership automaton:**
   Passing raw Lean `ByteArray` pointers directly into asynchronous kernel DMA conflicts with both Perceus in-place reuse (`lean_is_exclusive`) and asynchronous cancellation (`IORING_OP_ASYNC_CANCEL` does not reclaim a buffer until the *original* operation's CQE drains). Modeling every pinned slot explicitly as `free → userOwned → kernelInFlight → cancelling → userOwned` (`Uring/Region.lean`) paired with 64-bit generational `user_data` tokens solved both DMA aliasing and ABA collisions and proved directly verifiable (`T5a–T5g`, `T7`, `T12`).

4. **Non-SC Release-Acquire & Dekker verification is compact in pure Lean:**
   Representing C11 acquire/release with per-slot timestamped write histories (`SlotHistory`) and per-agent visibility views (`SlotView`) sufficed to prove both positive visibility (`T3`, `T10c`) and mechanized negative counterexamples (`relaxed_sq_tail_loses_visibility`, `T10d_relaxed_pbuf_tail_loses_descriptor`), while a lightweight Dekker/store-buffer model proved both `SQPOLL` lost-wakeup exclusion (`T11a`) and the exact unfenced lost-wakeup deadlock (`T11b`).

5. **Real-world Lean 4.36 FFI & Linux `io_uring` lessons:**
   - Scaling `http_echo` to 4 workers hit Linux's default `8 MiB` `RLIMIT_MEMLOCK` ceiling on `IORING_REGISTER_BUFFERS` (`ENOMEM`), exposing a latent C FFI bug where passing `lean_box(0)` instead of C `NULL` to `lean_decode_io_error` segfaulted on error paths, as well as lazy `lean_register_external_class` thread races (fixed with `pthread_once`).
   - Direct descriptors (`IORING_FILE_INDEX_ALLOC`) bypass the process fd table entirely, so Linux rejects `O_CLOEXEC` with `-EINVAL` on `openatDirect` and requires `IORING_REGISTER_FILE_ALLOC_RANGE` to enable kernel slot auto-allocation.
   - Using `IORING_SETUP_NO_SQARRAY` on Linux ≥ 6.6 eliminates the legacy `sq_array` indirection while a static identity `sq_array` keeps the logical model identical on older kernels.
   - Avoiding `bv_decide` in `Uring.Spec.*` (proving 64-bit `UserData` bit-packing via `Nat.eq_of_testBit_eq` + `omega`) keeps all `911` `Uring.Spec` declarations free of `Lean.ofReduceBool` and `Lean.trustCompiler`.

## License

Dual-licensed under either of:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

at your option (`MIT OR Apache-2.0`). Unless you explicitly state otherwise, any contribution
intentionally submitted for inclusion in this repository shall be dual-licensed as above, without
any additional terms or conditions.
