import Proofs.QuicFramesOutGateContext
import Proofs.QuicFramesOutARM64AckBound

namespace Quic.FramesOut.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.FramesOut.Registered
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
    ((80,ctx.c.need.toBitVec)::dataSlots a)
  values : GateValues a.b ctx.before ctx.gate
  sp : t.sp = childSP os.profile a.b
  arg0 : reg t 0 = a.b.connection
  arg1 : reg t 1 = a.b.packet + 40
  arg2 : reg t 2 = gateSpace os.profile a.b
  arg3 : reg t 3 = localPtr os.profile a.b 48
  arg4 : reg t 4 = localPtr os.profile a.b 56
  live : t.status = .Running

end Quic.FramesOut.ARM64
