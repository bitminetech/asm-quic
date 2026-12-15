import Proofs.QuicCheckEventX86_64Bounds

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false
open Quic.Vget.X86_64 (allOnes)
def arith121 (c : Call os) (s : Cpu) (x : Address) :=
  {s with regs := {s.regs with rax := (x+64)}, flags := Flags.add .q x 64 s.flags, rip := atByte c.d.a.entry 125}

theorem Live.arith121At (h : Live c s) (x : Address) : Live c (arith121 c s x) := by
  refine ⟨h.kept,h.running,h.sp,h.amb,?_,h.direction,h.event,h.room,h.output⟩
  intro q ok
  apply Eq.trans _ (h.saved q ok)
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem op121 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 121)
    {x : Address} (hx : s.regs.rax = x) :
    Route c s [ev c.d.a 121] (arith121 c s x) := by
  refine quiet (i := 32) (op := ⟨.bin .add .q (.reg .rax) (.imm 64),4⟩) (by decide) pc h.running h.kept rfl rfl ?_
  simp [arith121,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,Flags.addResult,hx,
    pc,atByte,BitVec.add_assoc]

def arith192 (c : Call os) (s : Cpu) (x : Address) :=
  {s with regs := {s.regs with r8 := (x-32)}, flags := Flags.sub .q x 32 s.flags, rip := atByte c.d.a.entry 196}

theorem Live.arith192At (h : Live c s) (x : Address) : Live c (arith192 c s x) := by
  refine ⟨h.kept,h.running,h.sp,h.amb,?_,h.direction,h.event,h.room,h.output⟩
  intro q ok
  apply Eq.trans _ (h.saved q ok)
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem op192 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 192)
    {x : Address} (hx : s.regs.r8 = x) :
    Route c s [ev c.d.a 192] (arith192 c s x) := by
  refine quiet (i := 54) (op := ⟨.bin .sub .q (.reg .r8) (.imm 32),4⟩) (by decide) pc h.running h.kept rfl rfl ?_
  simp [arith192,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,Flags.subResult,hx,
    pc,atByte,BitVec.add_assoc]

end Quic.CheckEvent.X86_64
