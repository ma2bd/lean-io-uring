# `lean-io-uring`

A post-POSIX asynchronous I/O subsystem for Lean 4 backed directly by Linux's shared-memory
`io_uring` submission and completion queues, accompanied by a weak-memory Release-Acquire
specification and mechanized proofs in pure Lean 4.

Inspired by Anil Madhavapeddy's proposal,
[*An io_uring IO implementation for Lean*](https://anil.recoil.org/ideas/lean-io-uring-backend).

**The live manual is in `doc/`** — a Verso manual built as a sibling Lake package that pulls
every declaration, signature, and docstring straight from the Lean source at build time.

## Build & Test (Linux)

```sh
# 1. Verify C ABI offsets, sizes, opcodes, and errno constants against <linux/io_uring.h>
cc -Wall -Wextra -Werror -std=c11 c/abi_check.c -o /tmp/abi_check && /tmp/abi_check

# 2. Build library, C shim, proofs, tests, and M3 demos
lake build uring_m0_test urcp http_echo

# 3. Run M0 + M1 + M2 simulator and real Linux io_uring integration tests
lake exe uring_m0_test

# 4. Run the axiom audit (zero sorry/unsafe anywhere; Uring.Spec uses only propext/choice/Quot.sound)
lake env lean Audit.lean

# 5. Run reproducible M3 benchmarks on local ext4 (urcp, O_DIRECT, strace, wrk HTTP echo)
./bench/run_benchmarks.sh
```

## Verso Manual (`doc/`)

`doc/` is a sibling Lake package (requiring `lean-io-uring` by local path `".."` and Verso from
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
| `Uring/ABI.lean` | Power-of-two `RingGeom`, opcodes, generational `UserData`, 64B `RawSqe`, 16B `RawCqe` |
| `Uring/RingMem.lean` | `RingMem` monadic boundary + generic SPSC `RingState` |
| `Uring/Sim.lean` | Pure kernel simulator (`FIFO`, adversarial `LIFO`, `IORING_FEAT_NODROP` CQ overflow) |
| `Uring/FFI.lean` | Lean FFI bindings (`RawRing`, `RawRegion`, `LinuxRing`) |
| `Uring/Region.lean` | Pinned fixed-buffer `RegionState` / `RegionPool` ownership state machine |
| `Uring/Core.lean` | Typed `CoreOp`, generational `InFlightTable` (ABA prevention), `CoreEngine` |
| `Uring/Runtime.lean` | Single-domain SPSC cooperative `Reactor`, `UringM`, structured concurrency `Switch` |
| `Uring/Flow.lean` | Eio-style `File`, `Socket`, `Listener`, `Flow.Source`/`Sink`, zero-copy `Flow.copy`, `copyFileParallel` |
| `Uring/Async.lean` | `AsyncRing` multi-threaded `IO.Promise` / `Task` bridge via Linux `eventfd` |
| `Uring/Spec/` | Pure Lean 4 formal semantics (`Abstract`, `Modular`, `RAView`), proofs **T1–T5** (`Proofs`, `Ownership`), and executable `RingState` refinement (`ExecBridge`) |
| `examples/` | Standalone demos: `urcp` (parallel file copy) and `http_echo` (async HTTP/1.1 keep-alive server) |
| `bench/` | Reference C `liburing` ceiling (`urcp_c.c`) and reproducible benchmark harness (`run_benchmarks.sh`) |
| `Audit.lean` | Axiom checker across all `Uring.*` and `Uring.Spec.*` declarations |
| `doc/` | Sibling Verso manual package |
