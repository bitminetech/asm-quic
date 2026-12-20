import Proofs.QuicAppFramesGateContext
import Proofs.QuicAppFramesX86Prepare
import Proofs.QuicAppFramesX86Invoke

namespace Quic.AppFrames.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

/-- The x86 caller keeps the complete retirement sequence above the gate arguments. -/
def gateSlots (a : Invocation os) (c : Control) :=
  if c = .retire then (64,a.b.q.sequence.toBitVec) :: controlSlots a else controlSlots a

structure LiveGate (a : Invocation os) (t : Cpu) (ctx : GateContext) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.child .admission
  returning : t.mem.readSize .q t.regs.rsp = resume a.b (gateCall ctx.c)
  bank : Installed os.profile a.b ctx.before (bytes t.mem)
    ((48,ctx.c.need.toBitVec)::gateSlots a ctx.c)
  values : GateValues a.b ctx.before ctx.gate
  sp : t.regs.rsp = childSP os.profile a.b
  arena : t.regs.r15 = a.b.arena
  packet : t.regs.r14 = a.b.packet
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.atByte ctx.n
  limit : t.regs.r13 = a.b.atByte a.b.q.room
  arg0 : t.regs.rdi = a.b.connection
  arg1 : t.regs.rsi = a.b.packet + 40
  arg2 : t.regs.rdx = gateSpace os.profile a.b
  arg3 : t.regs.rcx = localPtr os.profile a.b 48
  arg4 : t.regs.r8 = localPtr os.profile a.b 56
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

end Quic.AppFrames.X86_64
