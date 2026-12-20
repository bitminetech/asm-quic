import Proofs.QuicStreamOutX86Byte

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def inst198 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 4,rip := s.rip+5}

theorem at_inst198 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 198) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 4), 5⟩] s (inst198 s) := by
  apply wrapperAt e.geometry (size os _) 198 ⟨.mov .b (.mem {base := some .r12}) (.imm 4), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst198
  all_goals try rfl

def inst203 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst203 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 203) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst203 s) := by
  apply wrapperAt e.geometry (size os _) 203 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst203
  all_goals try rfl

def inst484 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 5,rip := s.rip+5}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 484) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 5), 5⟩] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) 484 ⟨.mov .b (.mem {base := some .r12}) (.imm 5), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst484
  all_goals try rfl

def inst489 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst489 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 489) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst489 s) := by
  apply wrapperAt e.geometry (size os _) 489 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst489
  all_goals try rfl

def inst734 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 17,rip := s.rip+5}

theorem at_inst734 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 734) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 17), 5⟩] s (inst734 s) := by
  apply wrapperAt e.geometry (size os _) 734 ⟨.mov .b (.mem {base := some .r12}) (.imm 17), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst734
  all_goals try rfl

def inst739 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst739 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 739) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst739 s) := by
  apply wrapperAt e.geometry (size os _) 739 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst739
  all_goals try rfl

end Quic.StreamOut.X86_64
