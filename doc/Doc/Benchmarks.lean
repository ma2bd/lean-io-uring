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

## Small-file workload (`1,000 × 8 KiB` files): a post-POSIX finding

* *Lean blocking `IO.FS`*: `11.4 ms` (`684.0 MiB/s`)
* *`lean-io-uring` (`QD=32`)*: `17.1 ms` (`456.2 MiB/s`)

Why is blocking `IO.FS` faster here? Because `File.openRead` and `File.openWrite` currently issue
synchronous POSIX `open()` calls (`2,000` synchronous `openat` syscalls for 1,000 tiny files in
hot page cache), while each file needs only a single 8 KiB read and write. Eliminating that
remaining POSIX boundary by submitting `IORING_OP_OPENAT` through the ring directly illustrates
the thesis of Anil Madhavapeddy's VMIL 2025 keynote: partial POSIX/ring hybrids still pay the
per-syscall cost on metadata-heavy paths.

# Demo 2: `http_echo` — Single-domain async HTTP/1.1 keep-alive server

`examples/HttpEcho.lean` drives `IORING_OP_ACCEPT`, `IORING_OP_RECV`, `IORING_OP_SEND`, and
`IORING_OP_CLOSE` on a single-threaded `Reactor` (`entries=512`, `slots=512`, zero mutexes). Each
connection fiber checks out one pinned `RegionPool` slot, preloads the HTTP/1.1 response once into
the upper half of the slot, and serves keep-alive requests with zero per-request heap copies via
`Socket.sendSlotRangeAll`.

Benchmarked with `wrk` (`2` load threads, `5s` runs, zero socket errors):

* *32 concurrent connections*: *`115,833 req/s`* (`590,706` requests in `5.10s`), median latency `263 µs`, *p99 `324 µs`*
* *128 concurrent connections*: *`108,698 req/s`* (`543,576` requests in `5.00s`), median latency `1.16 ms`, *p99 `1.30 ms`*
