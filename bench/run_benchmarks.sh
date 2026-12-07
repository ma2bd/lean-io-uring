#!/usr/bin/env bash
# Reproducible M3 Benchmark Harness for lean-io-uring.
# Runs on the VM's native ext4 disk ($HOME/bench-data) to avoid virtiofs distortion.
set -euo pipefail

REPO_DIR="$(cd "$(dirname "$0")/.." && pwd)"
BENCH_DIR="${BENCH_DIR:-$HOME/bench-data}"
URCP="$REPO_DIR/.lake/build/bin/urcp"
HTTP_ECHO="$REPO_DIR/.lake/build/bin/http_echo"
URCP_C="/tmp/urcp_c"

echo "=== Building C liburing ceiling reference ==="
cc -O2 -Wall -Wextra "$REPO_DIR/bench/urcp_c.c" -luring -o "$URCP_C"

mkdir -p "$BENCH_DIR/small_src" "$BENCH_DIR/small_dst"

# 1. Prepare 256 MiB source file on local ext4
LARGE_SRC="$BENCH_DIR/large_256m.bin"
LARGE_DST="$BENCH_DIR/large_256m_out.bin"
if [ ! -f "$LARGE_SRC" ]; then
  echo "Generating 256 MiB source file on local ext4 ($LARGE_SRC)..."
  dd if=/dev/urandom of="$LARGE_SRC" bs=1M count=256 status=none
fi

echo ""
echo "=== Benchmark 1: 256 MiB Large File Copy (64 KiB chunks, local ext4) ==="
echo "--- Warmup + Timed runs ---"
"$URCP" --mode=blocking --chunk=65536 "$LARGE_SRC" "$LARGE_DST" >/dev/null
"$URCP" --mode=blocking --chunk=65536 "$LARGE_SRC" "$LARGE_DST"
"$URCP" --mode=uring --depth=1 --chunk=65536 "$LARGE_SRC" "$LARGE_DST"
"$URCP" --mode=uring --depth=16 --chunk=65536 "$LARGE_SRC" "$LARGE_DST"
"$URCP" --mode=uring --depth=64 --chunk=65536 "$LARGE_SRC" "$LARGE_DST"
"$URCP_C" --depth=64 --chunk=65536 "$LARGE_SRC" "$LARGE_DST"

echo ""
echo "--- O_DIRECT (bypasses Linux page cache; measures true async NVMe/virtio-blk pipelining) ---"
if "$URCP" --mode=uring --depth=1 --chunk=65536 --direct "$LARGE_SRC" "$LARGE_DST" 2>/dev/null; then
  "$URCP" --mode=uring --depth=16 --chunk=65536 --direct "$LARGE_SRC" "$LARGE_DST"
  "$URCP" --mode=uring --depth=64 --chunk=65536 --direct "$LARGE_SRC" "$LARGE_DST"
  "$URCP_C" --depth=64 --chunk=65536 --direct "$LARGE_SRC" "$LARGE_DST"
else
  echo "(O_DIRECT unsupported on this filesystem; skipped)"
fi

echo ""
echo "--- Syscall counts on 64 MiB copy (strace -f -c) ---"
MED_SRC="$BENCH_DIR/med_64m.bin"
MED_DST="$BENCH_DIR/med_64m_out.bin"
if [ ! -f "$MED_SRC" ]; then
  dd if=/dev/urandom of="$MED_SRC" bs=1M count=64 status=none
fi
echo "[blocking IO.FS]"
strace -f -c -e trace=read,write,io_uring_enter "$URCP" --mode=blocking --chunk=65536 "$MED_SRC" "$MED_DST" 2>&1 | tail -n 10
echo "[lean-io-uring QD=64]"
strace -f -c -e trace=read,write,io_uring_enter "$URCP" --mode=uring --depth=64 --chunk=65536 "$MED_SRC" "$MED_DST" 2>&1 | tail -n 10

# 2. Many small files (1000 x 8 KiB)
SMALL_COUNT=1000
if [ ! -f "$BENCH_DIR/small_src/f_999.bin" ]; then
  echo ""
  echo "Generating $SMALL_COUNT x 8 KiB files on local ext4..."
  python3 -c "
import os
d = '$BENCH_DIR/small_src'
data = os.urandom(8192)
for i in range($SMALL_COUNT):
    with open(f'{d}/f_{i}.bin', 'wb') as f:
        f.write(data)
"
fi

echo ""
echo "=== Benchmark 2: $SMALL_COUNT x 8 KiB Small Files Copy (local ext4) ==="
"$URCP" --many --mode=blocking --chunk=8192 "$BENCH_DIR/small_src" "$BENCH_DIR/small_dst" "$SMALL_COUNT"
"$URCP" --many --mode=uring --depth=32 --chunk=8192 "$BENCH_DIR/small_src" "$BENCH_DIR/small_dst" "$SMALL_COUNT"
"$URCP" --many --mode=uring --depth=64 --chunk=8192 "$BENCH_DIR/small_src" "$BENCH_DIR/small_dst" "$SMALL_COUNT"

# 3. HTTP/1.1 Keep-Alive Echo Server (wrk)
echo ""
echo "=== Benchmark 3: Async HTTP/1.1 Keep-Alive Server (wrk) ==="
HTTP_PORT=18080
"$HTTP_ECHO" --port="$HTTP_PORT" --entries=512 --slots=512 > /tmp/http_echo.log 2>&1 &
SRV_PID=$!
trap 'kill "$SRV_PID" 2>/dev/null || true' EXIT
sleep 0.5
cat /tmp/http_echo.log

echo "--- wrk: 2 threads, 32 connections, 5s ---"
wrk -t2 -c32 -d5s --latency "http://127.0.0.1:$HTTP_PORT/"
echo "--- wrk: 2 threads, 128 connections, 5s ---"
wrk -t2 -c128 -d5s --latency "http://127.0.0.1:$HTTP_PORT/"

kill "$SRV_PID" 2>/dev/null || true
wait "$SRV_PID" 2>/dev/null || true
echo ""
echo "=== All M3 benchmarks complete ==="
