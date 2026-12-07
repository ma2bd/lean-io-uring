/-
  examples/HttpEcho.lean

  M3 Demo 2: Single-Domain Async HTTP/1.1 Keep-Alive Echo Server powered by `lean-io-uring`.

  Exercises the full socket opcode path (`IORING_OP_ACCEPT`, `IORING_OP_RECV`,
  `IORING_OP_SEND`, `IORING_OP_CLOSE`) with automatic SQ batching across concurrent
  client fibers under `Switch` structured concurrency.

  Usage:
    http_echo [--port=8080] [--entries=256] [--slots=256] [--max-conns=0] [--echo]
    (`--max-conns=0` runs indefinitely; non-zero exits cleanly after N connections.)
-/
import Uring

open Uring

/-- Build an HTTP/1.1 200 OK keep-alive response carrying `body`. -/
private def buildHttpResponse (body : ByteArray) : ByteArray :=
  let hdr :=
    s!"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: {body.size}\r\nConnection: keep-alive\r\n\r\n"
  hdr.toUTF8 ++ body

/-- Pre-built static keep-alive response for zero-copy static benchmark mode. -/
private def staticResponse : ByteArray :=
  buildHttpResponse "hello from lean-io-uring\n".toUTF8

/-- Serve a single HTTP/1.1 keep-alive connection using one pinned buffer slot.
    In default mode, preloads `staticResponse` once into `[rxMax, rxMax + resp.size)`
    and transmits it directly via `Socket.sendSlotRangeAll` (zero per-request memcpy). -/
private def handleClient (conn : Socket) (echoMode : Bool) (reqCounter : IO.Ref Nat) : UringM Unit := do
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    let cap ← r.slotSize
    let rxMax : UInt32 := min 2048 (cap / 2)
    let txOff : UInt32 := rxMax
    if !echoMode then
      r.writeSlotBytes slot staticResponse txOff
    let mut alive := true
    while alive do
      try
        let n ← conn.recvSlot slot rxMax
        if n == 0 then
          alive := false
        else
          reqCounter.modify (· + 1)
          if echoMode then
            let req ← r.readSlotBytes slot (UInt32.ofNat n)
            let reply := buildHttpResponse req
            if reply.size ≤ cap.toNat then
              r.writeSlotBytes slot reply 0
              conn.sendSlotAll slot reply.size.toUInt32
            else
              conn.sendAll reply
          else
            conn.sendSlotRangeAll slot txOff staticResponse.size.toUInt32
      catch _ =>
        alive := false
  conn.close

private def parseNatArg (flag val : String) : IO Nat :=
  match val.toNat? with
  | some n => return n
  | none => throw (IO.userError s!"Invalid integer for {flag}: {val}")

def main (args : List String) : IO UInt32 := do
  let mut port : Nat := 8080
  let mut entries : Nat := 256
  let mut slots : Nat := 256
  let mut maxConns : Nat := 0
  let mut echoMode : Bool := false

  for arg in args do
    if arg.startsWith "--port=" then
      port ← parseNatArg "--port" (arg.drop 7).toString
    else if arg.startsWith "--entries=" then
      entries ← parseNatArg "--entries" (arg.drop 10).toString
    else if arg.startsWith "--slots=" then
      slots ← parseNatArg "--slots" (arg.drop 8).toString
    else if arg.startsWith "--max-conns=" then
      maxConns ← parseNatArg "--max-conns" (arg.drop 12).toString
    else if arg == "--echo" then
      echoMode := true
    else if arg == "--help" || arg == "-h" then
      IO.println "Usage: http_echo [--port=8080] [--entries=256] [--slots=256] [--max-conns=0] [--echo]"
      return 0

  let reqCounter ← IO.mkRef (0 : Nat)

  Reactor.run (entries := UInt32.ofNat entries) (bufSlots := UInt32.ofNat slots) (bufSize := 4096) do
    Switch.run fun sw => do
      let listener ← Listener.bindLoopback sw (UInt16.ofNat port) 512
      IO.println s!"http_echo listening on 127.0.0.1:{listener.port} (entries={entries}, slots={slots}, echo={echoMode})"
      (← IO.getStdout).flush
      let mut accepted : Nat := 0
      while maxConns == 0 || accepted < maxConns do
        let conn ← listener.accept sw
        accepted := accepted + 1
        sw.fork (handleClient conn echoMode reqCounter)

  let totalReqs ← reqCounter.get
  IO.println s!"http_echo exited cleanly after serving {totalReqs} requests"
  return 0
