import Proofs.QuicAppFramesX86Byte

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst129 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 30,rip := s.rip+5}

theorem at_inst129 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 129) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 30), 5⟩] s (inst129 s) := by
  apply wrapperAt e.geometry (size os _) 129 ⟨.mov .b (.mem {base := some .r12}) (.imm 30), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst129
  all_goals try rfl

def inst134 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst134 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 134) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst134 s) := by
  apply wrapperAt e.geometry (size os _) 134 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst134
  all_goals try rfl

def inst372 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 25,rip := s.rip+5}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 372) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 25), 5⟩] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) 372 ⟨.mov .b (.mem {base := some .r12}) (.imm 25), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst372
  all_goals try rfl

def inst377 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst377 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 377) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst377 s) := by
  apply wrapperAt e.geometry (size os _) 377 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst377
  all_goals try rfl

def inst561 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 16,rip := s.rip+5}

theorem at_inst561 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 561) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 16), 5⟩] s (inst561 s) := by
  apply wrapperAt e.geometry (size os _) 561 ⟨.mov .b (.mem {base := some .r12}) (.imm 16), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst561
  all_goals try rfl

def inst566 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst566 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 566) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst566 s) := by
  apply wrapperAt e.geometry (size os _) 566 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst566
  all_goals try rfl

def inst746 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 18,rip := s.rip+5}

theorem at_inst746 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 746) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 18), 5⟩] s (inst746 s) := by
  apply wrapperAt e.geometry (size os _) 746 ⟨.mov .b (.mem {base := some .r12}) (.imm 18), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst746
  all_goals try rfl

def inst751 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst751 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 751) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst751 s) := by
  apply wrapperAt e.geometry (size os _) 751 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst751
  all_goals try rfl

end Quic.AppFrames.X86_64
