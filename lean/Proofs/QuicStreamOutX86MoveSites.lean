import Proofs.QuicStreamOutMoveLoss
import Proofs.QuicStreamOutX86SelectLoss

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

def inst942 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst942 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 942) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst942 s) := by
  apply wrapperAt e.geometry (size os _) 942 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst942
  all_goals try rfl

def inst945 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+388) else {s with rip := s.rip+6}

theorem at_inst945 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 945) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 388, 6⟩] s (inst945 s) := by
  apply wrapperAt e.geometry (size os _) 945 ⟨.jcc .e 388, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst945
  all_goals try rfl

def inst951 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.mem.readSize .q (s.regs.rbp+136)},flags := Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+136)) s.flags,rip := s.rip+7}

theorem at_inst951 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 951) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rbp, disp := 136}), 7⟩] s (inst951 s) := by
  apply wrapperAt e.geometry (size os _) 951 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rbp, disp := 136}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst951
  all_goals try rfl

def inst958 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+136) s.regs.rax,rip := s.rip+7}

theorem at_inst958 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 958) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 136}) (.reg .rax), 7⟩] s (inst958 s) := by
  apply wrapperAt e.geometry (size os _) 958 ⟨.mov .q (.mem {base := some .rbp, disp := 136}) (.reg .rax), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst958
  all_goals try rfl

def inst965 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+144)) s.flags,rip := s.rip+7}

theorem at_inst965 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 965) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 144}), 7⟩] s (inst965 s) := by
  apply wrapperAt e.geometry (size os _) 965 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 144}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst965
  all_goals try rfl

def inst972 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-67)) else {s with rip := s.rip+2}

theorem at_inst972 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 972) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-67), 2⟩] s (inst972 s) := by
  apply wrapperAt e.geometry (size os _) 972 ⟨.jcc .b (-67), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst972
  all_goals try rfl

end Quic.StreamOut.X86_64
