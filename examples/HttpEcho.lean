/-
  examples/HttpEcho.lean

  M3 + M6 Demo: Async HTTP/1.1 Keep-Alive Echo Server powered by `lean-io-uring`.

  Features:
    - Single-domain SPSC `Reactor` + `Switch` structured concurrency
    - Optional `--multishot` (`IORING_ACCEPT_MULTISHOT` + `IORING_CQE_F_MORE`)
    - Optional `--workers=N` (thread-per-core independent SPSC `Reactor`s bound via `SO_REUSEPORT`)
    - Optional `--sqpoll` (`IORING_SETUP_SQPOLL`)

  Usage:
    http_echo [--port=8080] [--entries=256] [--slots=256] [--workers=1] [--multishot] [--sqpoll] [--max-conns=0] [--echo]
-/
import Uring

open Uring

private def buildHttpResponse (body : ByteArray) : ByteArray :=
  let hdr :=
    s!"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: {body.size}\r\nConnection: keep-alive\r\n\r\n"
  hdr.toUTF8 ++ body

private def staticResponse : ByteArray :=
  buildHttpResponse "hello from lean-io-uring\n".toUTF8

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

private def handleClientMultishotRecv (conn : Socket) (br : BufferRing) (reqCounter : IO.Ref Nat) :
    UringM Unit := do
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    r.writeSlotBytes slot staticResponse 0
    try
      br.recvMultishotCount conn fun _ => do
        reqCounter.modify (· + 1)
        conn.sendSlotRangeAll slot 0 staticResponse.size.toUInt32
    catch _ =>
      pure ()
  conn.close

private def runWorker (workerId port entries slots maxConns : Nat)
    (echoMode multishot multishotRecv sqpoll : Bool) : IO Nat := do
  let reqCounter ← IO.mkRef (0 : Nat)
  let setupFlags := if sqpoll then SetupFlags.sqpoll else SetupFlags.none
  Reactor.run (entries := UInt32.ofNat entries) (bufferSlots := UInt32.ofNat slots)
      (bufferSize := 4096) (setupFlags := setupFlags) do
    Switch.run fun sw => do
      let br? : Option BufferRing ←
        if multishotRecv then
          some <$> BufferRing.create sw 256 2048 0
        else
          pure none
      let listener ← Listener.bindLoopback sw (UInt16.ofNat port) 512
      if workerId == 0 then
        IO.println s!"http_echo listening on 127.0.0.1:{listener.port} (entries={entries}, slots={slots}, multishot={multishot}, multishot_recv={multishotRecv}, sqpoll={sqpoll}, echo={echoMode})"
        (← IO.getStdout).flush
      let onConn (conn : Socket) : UringM Unit :=
        match br? with
        | some br => handleClientMultishotRecv conn br reqCounter
        | none    => handleClient conn echoMode reqCounter
      if multishot then
        listener.acceptMultishot sw maxConns onConn
      else
        let mut accepted : Nat := 0
        while maxConns == 0 || accepted < maxConns do
          let conn ← listener.accept sw
          accepted := accepted + 1
          sw.fork (onConn conn)
  reqCounter.get

private def parseNatArg (flag val : String) : IO Nat :=
  match val.toNat? with
  | some n => return n
  | none => throw (IO.userError s!"Invalid integer for {flag}: {val}")

def main (args : List String) : IO UInt32 := do
  let mut port : Nat := 8080
  let mut entries : Nat := 256
  let mut slots : Nat := 256
  let mut workers : Nat := 1
  let mut maxConns : Nat := 0
  let mut echoMode : Bool := false
  let mut multishot : Bool := false
  let mut multishotRecv : Bool := false
  let mut sqpoll : Bool := false

  for arg in args do
    if arg.startsWith "--port=" then
      port ← parseNatArg "--port" (arg.drop 7).toString
    else if arg.startsWith "--entries=" then
      entries ← parseNatArg "--entries" (arg.drop 10).toString
    else if arg.startsWith "--slots=" then
      slots ← parseNatArg "--slots" (arg.drop 8).toString
    else if arg.startsWith "--workers=" then
      workers ← parseNatArg "--workers" (arg.drop 10).toString
    else if arg.startsWith "--max-conns=" then
      maxConns ← parseNatArg "--max-conns" (arg.drop 12).toString
    else if arg == "--echo" then
      echoMode := true
    else if arg == "--multishot" then
      multishot := true
    else if arg == "--multishot-recv" then
      multishotRecv := true
    else if arg == "--sqpoll" then
      sqpoll := true
    else if arg == "--help" || arg == "-h" then
      IO.println "Usage: http_echo [--port=8080] [--entries=256] [--slots=256] [--workers=1] [--multishot] [--multishot-recv] [--sqpoll] [--max-conns=0] [--echo]"
      return 0

  let nWorkers := max 1 workers
  if nWorkers == 1 then
    let totalReqs ← runWorker 0 port entries slots maxConns echoMode multishot multishotRecv sqpoll
    IO.println s!"http_echo exited cleanly after serving {totalReqs} requests"
  else
    IO.println s!"http_echo spawning {nWorkers} independent SO_REUSEPORT SPSC reactors on port {port}"
    (← IO.getStdout).flush
    let mut tasks : Array (Task (Except IO.Error Nat)) := #[]
    for wid in [:nWorkers] do
      let t ← IO.asTask (prio := .dedicated) (runWorker wid port entries slots maxConns echoMode multishot multishotRecv sqpoll)
      tasks := tasks.push t
    let mut totalReqs : Nat := 0
    for t in tasks do
      match t.get with
      | .ok n => totalReqs := totalReqs + n
      | .error e => throw e
    IO.println s!"http_echo ({nWorkers} workers) exited cleanly after serving {totalReqs} requests"
  return 0
