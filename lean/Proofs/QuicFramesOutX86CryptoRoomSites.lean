import Proofs.QuicFramesOutX86CryptoTest

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst680 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r13},rip := s.rip+3}

theorem at_inst680 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 680) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩] s (inst680 s) := by
  apply wrapperAt e.geometry (size os _) 680 ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst680
  all_goals try rfl

def inst683 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-s.regs.r12},flags := Flags.sub .q s.regs.rdx s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst683 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 683) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩] s (inst683 s) := by
  apply wrapperAt e.geometry (size os _) 683 ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst683
  all_goals try rfl

def inst686 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 11 s.flags,rip := s.rip+4}

theorem at_inst686 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 686) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 11), 4⟩] s (inst686 s) := by
  apply wrapperAt e.geometry (size os _) 686 ⟨.bin .cmp .q (.reg .rdx) (.imm 11), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst686
  all_goals try rfl

def inst690 (s : Cpu) : Cpu :=
  if Cc.be.eval s.flags then s.setRipChecked (s.rip+6+333) else {s with rip := s.rip+6}

theorem at_inst690 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 690) :
    Path engine os.profile a.b [observe s ⟨.jcc .be 333, 6⟩] s (inst690 s) := by
  apply wrapperAt e.geometry (size os _) 690 ⟨.jcc .be 333, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst690
  all_goals try rfl

end Quic.FramesOut.X86_64
