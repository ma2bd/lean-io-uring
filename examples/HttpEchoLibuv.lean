/-
  examples/HttpEchoLibuv.lean

  M11 Head-to-Head Baseline: Async HTTP/1.1 Keep-Alive Server built directly on Lean 4.36's
  upstream `Std.Async.TCP` (`libuv`) stack, serving the exact same response as `examples/HttpEcho.lean`.

  Usage:
    http_echo_libuv [--port=8081] [--max-conns=0]
-/
import Std.Async
import Std.Async.TCP

open Std.Async
open Std.Net

private def buildHttpResponse (body : ByteArray) : ByteArray :=
  let hdr :=
    s!"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: {body.size}\r\nConnection: keep-alive\r\n\r\n"
  hdr.toUTF8 ++ body

private def staticResponse : ByteArray :=
  buildHttpResponse "hello from lean-io-uring\n".toUTF8

private def handleClient (client : TCP.Socket.Client) (reqCounter : IO.Ref Nat) : Async Unit := do
  try
    client.noDelay
    let mut alive := true
    while alive do
      match ← client.recv? 2048 with
      | none => alive := false
      | some bytes =>
        if bytes.isEmpty then
          alive := false
        else
          reqCounter.modify (· + 1)
          client.send staticResponse
  catch _ =>
    pure ()
  try
    client.shutdown
  catch _ =>
    pure ()

private def parseNatArg (flag val : String) : IO Nat :=
  match val.toNat? with
  | some n => return n
  | none => throw (IO.userError s!"Invalid integer for {flag}: {val}")

def main (args : List String) : IO UInt32 := do
  let mut port : Nat := 8081
  let mut maxConns : Nat := 0
  for arg in args do
    if arg.startsWith "--port=" then
      port ← parseNatArg "--port" (arg.drop 7).toString
    else if arg.startsWith "--max-conns=" then
      maxConns ← parseNatArg "--max-conns" (arg.drop 12).toString
    else if arg == "--help" || arg == "-h" then
      IO.println "Usage: http_echo_libuv [--port=8081] [--max-conns=0]"
      return 0

  let reqCounter ← IO.mkRef (0 : Nat)
  let server ← TCP.Socket.Server.mk
  let addr := SocketAddress.v4 ⟨IPv4Addr.ofParts 127 0 0 1, UInt16.ofNat port⟩
  server.bind addr
  server.listen 512
  IO.println s!"http_echo_libuv listening on 127.0.0.1:{port}"
  (← IO.getStdout).flush

  let loop : Async Unit := do
    let mut accepted : Nat := 0
    while maxConns == 0 || accepted < maxConns do
      let client ← server.accept
      accepted := accepted + 1
      background (handleClient client reqCounter)
  loop.block
  let total ← reqCounter.get
  IO.println s!"http_echo_libuv exited after serving {total} requests"
  return 0
