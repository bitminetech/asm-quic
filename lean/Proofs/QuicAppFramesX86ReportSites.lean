import Proofs.QuicAppFramesX86Epilogue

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

def inst1023 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12 - s.mem.readSize .q (s.regs.rsp+104)},flags := Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rsp+104)) s.flags,rip := s.rip+5}

theorem at_inst1023 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1023) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r12) (.mem {base := some .rsp, disp := 104}), 5⟩] s (inst1023 s) := by
  apply wrapperAt e.geometry (size os _) 1023 ⟨.bin .sub .q (.reg .r12) (.mem {base := some .rsp, disp := 104}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1023
  all_goals try rfl

def inst1028 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+96)},rip := s.rip+5}

theorem at_inst1028 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1028) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 96}), 5⟩] s (inst1028 s) := by
  apply wrapperAt e.geometry (size os _) 1028 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 96}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1028
  all_goals try rfl

def inst1033 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rax s.regs.r12,rip := s.rip+3}

theorem at_inst1033 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1033) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rax}) (.reg .r12), 3⟩] s (inst1033 s) := by
  apply wrapperAt e.geometry (size os _) 1033 ⟨.mov .q (.mem {base := some .rax}) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1033
  all_goals try rfl

def inst1036 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst1036 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1036) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst1036 s) := by
  apply wrapperAt e.geometry (size os _) 1036 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1036
  all_goals try rfl

end Quic.AppFrames.X86_64
