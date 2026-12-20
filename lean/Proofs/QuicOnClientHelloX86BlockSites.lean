import Proofs.QuicOnClientHelloRemaining
import Proofs.QuicOnClientHelloX86BlockGuard

namespace Quic.OnClientHello.X86_64

open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}

def inst805 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13},rip := s.rip+3}

theorem at_inst805 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 805) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩] s (inst805 s) := by
  apply wrapperAt e.geometry (size os _) 805 ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst805
  all_goals try rfl

def inst808 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst808 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 808) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst808 s) := by
  apply wrapperAt e.geometry (size os _) 808 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst808
  all_goals try rfl

def inst811 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst811 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 811) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst811 s) := by
  apply wrapperAt e.geometry (size os _) 811 ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst811
  all_goals try rfl

def inst814 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+1644) else {s with rip := s.rip+6}

theorem at_inst814 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 814) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 1644, 6⟩] s (inst814 s) := by
  apply wrapperAt e.geometry (size os _) 814 ⟨.jcc .ne 1644, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst814
  all_goals try rfl

def inst820 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 820) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) 820 ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst820
  all_goals try rfl

end Quic.OnClientHello.X86_64
