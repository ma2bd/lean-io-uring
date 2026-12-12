import VersoManual

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Demos and Benchmarks" =>

%%%
shortTitle := "Demos & Benchmarks"
%%%

Milestone M3 builds two standalone applications directly on top of `Uring.Runtime` and
`Uring.Flow`—a parallel pipelined file copy (`examples/Urcp.lean`) and a single-domain async
HTTP/1.1 keep-alive server (`examples/HttpEcho.lean`)—and evaluates them against a naive blocking
Lean `IO.FS` baseline and a reference C `liburing` implementation (`bench/urcp_c.c`).

All measurements below were collected via `bench/run_benchmarks.sh` on the `lean-uring` Linux
`7.0.0-38-generic` (`aarch64`, 8 vCPUs, 16 GiB RAM) VM's native `ext4` disk (`~/bench-data`,
avoiding `virtiofs` distortion), built with Lean `4.36.0` and GCC `15.2.0` (`-O2`).

# Demo 1: `urcp` — Parallel pipelined file copy

`examples/Urcp.lean` mirrors `ocaml-uring/tests/urcp_lib.ml`. In `--mode=uring`, it registers a
`RegionPool` of `depth` page-aligned 64 KiB fixed buffers via `IORING_REGISTER_BUFFERS` and calls
`Flow.copyFileParallel`, running `depth` concurrent fibers that pipeline `IORING_OP_READ_FIXED`
directly into `IORING_OP_WRITE_FIXED` using the exact same pinned slot (zero copies into Lean's
heap). In `--mode=blocking`, it copies the same file using standard blocking `IO.FS.Handle.read`
and `IO.FS.Handle.write` with identical chunk sizes.

## 256 MiB file copy (64 KiB chunks, buffered ext4)

* *Lean blocking `IO.FS`*: `54.5 ms` (`4,692.7 MiB/s`)
* *`lean-io-uring` (`QD=1`, unbatched)*: `142.0 ms` (`1,802.2 MiB/s`) — isolates single-op ring round-trip cost
* *`lean-io-uring` (`QD=16`, fixed buffers)*: `42.2 ms` (`6,058.1 MiB/s`) — *1.29× faster* than blocking Lean `IO.FS`
* *`lean-io-uring` (`QD=64`, fixed buffers)*: `44.9 ms` (`5,695.7 MiB/s`)
* *Reference C `liburing` (`QD=64`, fixed buffers)*: `33.2 ms` (`7,707.2 MiB/s`) — our pure-Lean ring engine reaches *~79%* of hand-written C `liburing` throughput

## 256 MiB file copy (`O_DIRECT`, bypassing Linux page cache)

With `O_DIRECT`, every chunk hits the underlying block device without page-cache read-ahead,
isolating genuine asynchronous I/O pipelining:

* *`lean-io-uring` (`QD=1`, `O_DIRECT`)*: `345.3 ms` (`741.2 MiB/s`)
* *`lean-io-uring` (`QD=16`, `O_DIRECT`)*: `63.5 ms` (`4,031.0 MiB/s`) — *5.4× speedup*
* *`lean-io-uring` (`QD=64`, `O_DIRECT`)*: `45.8 ms` (`5,580.5 MiB/s`) — *7.5× speedup* over `QD=1`, reaching *80%* of C `liburing` (`6,986.0 MiB/s`, `36.6 ms`)

## Syscall reduction (`strace -f -c` on 64 MiB copy)

* *Lean blocking `IO.FS`*: `3,084` blocking I/O syscalls (`1,035` `read` + `2,049` `write`)
* *`lean-io-uring` (`QD=64`)*: `45` `io_uring_enter` syscalls — a *68.5× reduction* in I/O syscalls

## Small-file workload (`1,000 × 8 KiB` files): a post-POSIX finding (M3 → M5)

* *Lean blocking `IO.FS`*: `11.4 ms` (`684.0 MiB/s`, `2,000` synchronous `openat` syscalls)
* *`lean-io-uring` M3 (`QD=32`, synchronous `open()`)*: `17.1 ms` (`456.2 MiB/s`, `2,000` synchronous `openat` syscalls)
* *`lean-io-uring` M5 (`QD=32`, async `IORING_OP_OPENAT`)*: *`0` user `openat` syscalls* — all `6,000` file operations (`1,000` opens + `1,000` creates + `1,000` reads + `1,000` writes + `2,000` closes) complete in just *`121` `io_uring_enter` syscalls* (`strace -f -c`), directly confirming the thesis of Anil Madhavapeddy's VMIL 2025 keynote: eliminating the POSIX metadata boundary collapses per-file syscall overhead.

# Demo 2: `http_echo` — Single-domain & multi-core `SO_REUSEPORT` HTTP/1.1 server

`examples/HttpEcho.lean` drives `IORING_OP_ACCEPT` (single-shot or `--multishot` via
`IORING_ACCEPT_MULTISHOT` + `IORING_CQE_F_MORE`), `IORING_OP_RECV`, `IORING_OP_SEND`, and
`IORING_OP_CLOSE` on one independent SPSC `Reactor` per worker thread (zero shared ring state,
zero mutexes, Linux `SO_REUSEPORT` kernel load-balancing with `--workers=N`). Each connection
fiber checks out one pinned `RegionPool` slot, preloads the HTTP/1.1 response once into the upper
half of the slot, and serves keep-alive requests with zero per-request heap copies via
`Socket.sendSlotRangeAll`.

Benchmarked with `wrk` (`5s` runs, zero socket errors) head-to-head against an identical HTTP/1.1
keep-alive server built on Lean 4.36's upstream `Std.Async.TCP` (`libuv`) stack
(`examples/HttpEchoLibuv.lean`):

* *32 connections (`wrk -t2 -c32`)*:
  - Lean `Std.Async.TCP` (`libuv`): `35,675 req/s`, median `870 µs`, p99 `1.50 ms`
  - `lean-io-uring` (`--workers=1`): `113,446 req/s` (`3.18×` faster), median `268 µs`, p99 `312 µs`
  - `lean-io-uring` (`--workers=1 --multishot --multishot-recv`): *`176,230 req/s`* (*`4.94×` faster than `libuv`*, `+55%` single-core jump), median *`170 µs`*, *p99 `260 µs`* (`5.8×` lower p99)
* *128 connections (`wrk -t2 -c128`)*:
  - Lean `Std.Async.TCP` (`libuv`): `61,671 req/s`, median `2.05 ms`, p99 `2.75 ms`
  - `lean-io-uring` (`--workers=1`): *`112,187 req/s`* (`1.82×` faster), median `1.11 ms`, *p99 `1.35 ms`*
* *128 connections multi-core (`wrk -t4 -c128`)*:
  - Lean `Std.Async.TCP` (`libuv`, single `uv_loop`): `57,562 req/s`, median `2.19 ms`, p99 `2.99 ms`
  - `lean-io-uring` (`--workers=4 --multishot --multishot-recv`): *`494,570 req/s`* (*`8.59×` higher throughput*), median *`225 µs`*, *p99 `424 µs`* (*`7.1×` lower p99 latency*)
