import Proofs.QuicAppFramesX86Clear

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

def inst250 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 27,rip := s.rip+5}

theorem at_inst250 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 250) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 27), 5⟩] s (inst250 s) := by
  apply wrapperAt e.geometry (size os _) 250 ⟨.mov .b (.mem {base := some .r12}) (.imm 27), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst250
  all_goals try rfl

def inst255 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2376)},rip := s.rip+7}

theorem at_inst255 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 255) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2376}), 7⟩] s (inst255 s) := by
  apply wrapperAt e.geometry (size os _) 255 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2376}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst255
  all_goals try rfl

def inst262 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+1) s.regs.rax,rip := s.rip+5}

theorem at_inst262 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 262) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r12, disp := 1}) (.reg .rax), 5⟩] s (inst262 s) := by
  apply wrapperAt e.geometry (size os _) 262 ⟨.mov .q (.mem {base := some .r12, disp := 1}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst262
  all_goals try rfl

def inst267 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+9},flags := Flags.add .q s.regs.r12 9 s.flags,rip := s.rip+4}

theorem at_inst267 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 267) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.imm 9), 4⟩] s (inst267 s) := by
  apply wrapperAt e.geometry (size os _) 267 ⟨.bin .add .q (.reg .r12) (.imm 9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst267
  all_goals try rfl

end Quic.AppFrames.X86_64
