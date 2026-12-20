import Proofs.QuicAppFramesGateContext
import Proofs.QuicAppFramesARM64Prepare
import Proofs.QuicAppFramesARM64Invoke

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}

structure LiveGate (a : Invocation os) (t : Arm64.State) (ctx : GateContext) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.child .admission
  returning : reg t 30 = resume a.b (gateCall ctx.c)
  bank : Installed os.profile a.b ctx.before (bytes t.mem)
    ((48,ctx.c.need.toBitVec)::controlSlots a)
  values : GateValues a.b ctx.before ctx.gate
  sp : t.sp = childSP os.profile a.b
  arena : reg t 27 = a.b.arena
  packet : reg t 23 = a.b.packet
  connection : reg t 19 = a.b.connection
  cursor : reg t 21 = a.b.atByte ctx.n
  limit : reg t 22 = a.b.atByte a.b.q.room
  start : reg t 25 = a.b.cursor
  report : reg t 28 = a.b.report
  space : reg t 26 = a.b.request+8
  arg0 : reg t 0 = a.b.connection
  arg1 : reg t 1 = a.b.packet + 40
  arg2 : reg t 2 = gateSpace os.profile a.b
  arg3 : reg t 3 = localPtr os.profile a.b 48
  arg4 : reg t 4 = localPtr os.profile a.b 56
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18
  sequence : ctx.c = .retire → reg t 24 = a.b.q.sequence.toBitVec

end Quic.AppFrames.ARM64
