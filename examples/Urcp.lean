/-
  examples/Urcp.lean

  M3 Demo 1: Parallel Pipelined File Copy (`urcp`), modeled on `ocaml-uring/tests/urcp_lib.ml`.

  Usage:
    urcp [--mode=uring|blocking] [--depth=64] [--chunk=65536] [--direct] <src> <dst>
    urcp --many [--mode=uring|blocking] [--depth=32] [--chunk=8192] <srcDir> <dstDir> <count>
-/
import Uring

open Uring

private def formatMiBs (bytes : UInt64) (elapsedNs : Nat) : String :=
  if elapsedNs == 0 then "inf"
  else
    -- MiB/s * 10 = (bytes * 10_000_000_000) / (elapsedNs * 1048576)
    let scaled := (bytes.toNat * 10000000000) / (elapsedNs * 1048576)
    s!"{scaled / 10}.{scaled % 10}"

private def formatMs (elapsedNs : Nat) : String :=
  let tenths := elapsedNs / 100000
  s!"{tenths / 10}.{tenths % 10}"

/-- Naive blocking Lean `IO.FS.Handle` file copy baseline (same chunk size). -/
private def copyBlockingFile (srcPath dstPath : String) (chunkSize : Nat) : IO UInt64 := do
  let hSrc ← IO.FS.Handle.mk srcPath .read
  let hDst ← IO.FS.Handle.mk dstPath .write
  let mut total : UInt64 := 0
  let mut eof := false
  while !eof do
    let chunk ← hSrc.read chunkSize.toUSize
    if chunk.isEmpty then
      eof := true
    else
      hDst.write chunk
      total := total + UInt64.ofNat chunk.size
  hDst.flush
  return total

/-- `lean-io-uring` pipelined parallel file copy using registered fixed buffers (`RegionPool`). -/
private def copyUringFile (srcPath dstPath : String) (depth chunkSize : Nat) (direct : Bool) :
    IO UInt64 := do
  let entries : UInt32 := UInt32.ofNat (max 16 (depth * 2))
  let slots : UInt32 := UInt32.ofNat (max 4 depth)
  Reactor.run (entries := entries) (bufferSlots := slots) (bufferSize := UInt32.ofNat chunkSize) do
    Switch.run fun sw => do
      let src ← File.openRead sw srcPath direct
      let dst ← File.openWrite sw dstPath direct
      Flow.copyFileParallel src dst depth direct

/-- Many small files copy: blocking sequential baseline. -/
private def copyBlockingMany (srcDir dstDir : String) (count chunkSize : Nat) : IO UInt64 := do
  let mut total : UInt64 := 0
  for i in [:count] do
    let n ← copyBlockingFile s!"{srcDir}/f_{i}.bin" s!"{dstDir}/f_{i}.bin" chunkSize
    total := total + n
  return total

/-- Many small files copy: 100% ring-native concurrent `IORING_OP_OPENAT` + `READ_FIXED` +
    `WRITE_FIXED` + `CLOSE` workers (zero synchronous POSIX `open()` syscalls!). -/
private def copyUringMany (srcDir dstDir : String) (count depth chunkSize : Nat) : IO UInt64 := do
  let entries : UInt32 := UInt32.ofNat (max 64 (depth * 4))
  let slots : UInt32 := UInt32.ofNat (max 8 (depth * 2))
  let totalRef ← IO.mkRef (0 : UInt64)
  let nextIdxRef ← IO.mkRef (0 : Nat)
  Reactor.run (entries := entries) (bufferSlots := slots) (bufferSize := UInt32.ofNat chunkSize) do
    Switch.run fun sw => do
      for _ in [:max 1 depth] do
        sw.fork do
          let mut active := true
          while active do
            let idx? ← nextIdxRef.modifyGet fun i =>
              if i < count then (some i, i + 1) else (none, i)
            match idx? with
            | none => active := false
            | some i =>
              Switch.run fun fsw => do
                let fSrc ← File.openReadAsync fsw s!"{srcDir}/f_{i}.bin"
                let fDst ← File.openWriteAsync fsw s!"{dstDir}/f_{i}.bin"
                UringM.withSlot fun slot => do
                  let mut off : UInt64 := 0
                  let mut eof := false
                  while !eof do
                    let n ← fSrc.readFixedAt slot (UInt32.ofNat chunkSize) off
                    if n == 0 then
                      eof := true
                    else
                      fDst.writeFixedAllAt slot (UInt32.ofNat n) off
                      off := off + UInt64.ofNat n
                  totalRef.modify (· + off)
  totalRef.get

private def parseNatArg (flag val : String) : IO Nat :=
  match val.toNat? with
  | some n => return n
  | none => throw (IO.userError s!"Invalid integer for {flag}: {val}")

def main (args : List String) : IO UInt32 := do
  let mut mode : String := "uring"
  let mut depth : Nat := 32
  let mut chunk : Nat := 65536
  let mut direct : Bool := false
  let mut many : Bool := false
  let mut positional : List String := []

  for arg in args do
    if arg.startsWith "--mode=" then
      mode := (arg.drop 7).toString
    else if arg.startsWith "--depth=" then
      depth ← parseNatArg "--depth" (arg.drop 8).toString
    else if arg.startsWith "--chunk=" then
      chunk ← parseNatArg "--chunk" (arg.drop 8).toString
    else if arg == "--direct" then
      direct := true
    else if arg == "--many" then
      many := true
    else if arg == "--help" || arg == "-h" then
      IO.println "Usage:"
      IO.println "  urcp [--mode=uring|blocking] [--depth=32] [--chunk=65536] [--direct] <src> <dst>"
      IO.println "  urcp --many [--mode=uring|blocking] [--depth=32] [--chunk=8192] <srcDir> <dstDir> <count>"
      return 0
    else
      positional := positional ++ [arg]

  let t0 ← IO.monoNanosNow
  let bytes ←
    if many then
      match positional with
      | [srcDir, dstDir, countStr] =>
        let count ← parseNatArg "count" countStr
        if mode == "blocking" then
          copyBlockingMany srcDir dstDir count chunk
        else
          copyUringMany srcDir dstDir count depth chunk
      | _ => throw (IO.userError "Expected <srcDir> <dstDir> <count> with --many")
    else
      match positional with
      | [src, dst] =>
        if mode == "blocking" then
          copyBlockingFile src dst chunk
        else
          copyUringFile src dst depth chunk direct
      | _ => throw (IO.userError "Expected <src> <dst>")
  let t1 ← IO.monoNanosNow
  let elapsed := t1 - t0
  IO.println s!"urcp mode={mode} many={many} depth={depth} chunk={chunk} direct={direct} bytes={bytes} elapsed_ms={formatMs elapsed} throughput_MiB_s={formatMiBs bytes elapsed}"
  return 0
