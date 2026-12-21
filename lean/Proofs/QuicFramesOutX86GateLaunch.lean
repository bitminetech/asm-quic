import Proofs.QuicFramesOutGateContext
import Proofs.QuicFramesOutX86AckBound

namespace Quic.FramesOut.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

structure LiveGate (a : Invocation os) (t : Cpu) (ctx : GateContext) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.child .admission
  returning : t.mem.readSize .q t.regs.rsp = resume a.b (gateCall ctx.c)
  bank : Installed os.profile a.b ctx.before (bytes t.mem)
    ((112,ctx.c.need.toBitVec)::dataSlots a)
  values : GateValues a.b ctx.before ctx.gate
  sp : t.regs.rsp = childSP os.profile a.b
  arg0 : t.regs.rdi = a.b.connection
  arg1 : t.regs.rsi = a.b.packet + 40
  arg2 : t.regs.rdx = gateSpace os.profile a.b
  arg3 : t.regs.rcx = localPtr os.profile a.b 48
  arg4 : t.regs.r8 = localPtr os.profile a.b 56
  live : t.ms = none
  direction : t.flags.df = false

end Quic.FramesOut.X86_64
