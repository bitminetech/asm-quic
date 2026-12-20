import Proofs.QuicStreamOutFlow
import Proofs.QuicStreamOutX86FinishPair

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

def inst1057 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rbp+104)},rip := s.rip+4}

theorem at_inst1057 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1057) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rbp, disp := 104}), 4⟩] s (inst1057 s) := by
  apply wrapperAt e.geometry (size os _) 1057 ⟨.mov .q (.reg .r8) (.mem {base := some .rbp, disp := 104}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1057
  all_goals try rfl

def inst1061 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rbp+96)},rip := s.rip+4}

theorem at_inst1061 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1061) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rbp, disp := 96}), 4⟩] s (inst1061 s) := by
  apply wrapperAt e.geometry (size os _) 1061 ⟨.mov .q (.reg .r9) (.mem {base := some .rbp, disp := 96}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1061
  all_goals try rfl

def inst1065 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r9},rip := s.rip+3}

theorem at_inst1065 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1065) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .r9), 3⟩] s (inst1065 s) := by
  apply wrapperAt e.geometry (size os _) 1065 ⟨.mov .q (.reg .rdx) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1065
  all_goals try rfl

def inst1068 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-s.regs.r8},flags := Flags.sub .q s.regs.rdx s.regs.r8 s.flags,rip := s.rip+3}

theorem at_inst1068 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1068) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩] s (inst1068 s) := by
  apply wrapperAt e.geometry (size os _) 1068 ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1068
  all_goals try rfl

def inst1071 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+120)},rip := s.rip+4}

theorem at_inst1071 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1071) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 120}), 4⟩] s (inst1071 s) := by
  apply wrapperAt e.geometry (size os _) 1071 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 120}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1071
  all_goals try rfl

def inst1075 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r8},flags := Flags.sub .q s.regs.rax s.regs.r8 s.flags,rip := s.rip+3}

theorem at_inst1075 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1075) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩] s (inst1075 s) := by
  apply wrapperAt e.geometry (size os _) 1075 ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1075
  all_goals try rfl

def inst1078 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst1078 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1078) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 2, 2⟩] s (inst1078 s) := by
  apply wrapperAt e.geometry (size os _) 1078 ⟨.jcc .ae 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1078
  all_goals try rfl

def inst1080 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst1080 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1080) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst1080 s) := by
  apply wrapperAt e.geometry (size os _) 1080 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1080
  all_goals try rfl

def inst1082 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst1082 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1082) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩] s (inst1082 s) := by
  apply wrapperAt e.geometry (size os _) 1082 ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1082
  all_goals try rfl

def inst1085 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+3) else {s with rip := s.rip+2}

theorem at_inst1085 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1085) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 3, 2⟩] s (inst1085 s) := by
  apply wrapperAt e.geometry (size os _) 1085 ⟨.jcc .ae 3, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1085
  all_goals try rfl

def inst1087 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rax},rip := s.rip+3}

theorem at_inst1087 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1087) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩] s (inst1087 s) := by
  apply wrapperAt e.geometry (size os _) 1087 ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1087
  all_goals try rfl

def inst1090 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2112)},rip := s.rip+7}

theorem at_inst1090 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1090) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2112}), 7⟩] s (inst1090 s) := by
  apply wrapperAt e.geometry (size os _) 1090 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2112}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1090
  all_goals try rfl

def inst1097 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.mem.readSize .q (s.regs.rbx+2120)},flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbx+2120)) s.flags,rip := s.rip+7}

theorem at_inst1097 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1097) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbx, disp := 2120}), 7⟩] s (inst1097 s) := by
  apply wrapperAt e.geometry (size os _) 1097 ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbx, disp := 2120}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1097
  all_goals try rfl

def inst1104 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst1104 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1104) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 2, 2⟩] s (inst1104 s) := by
  apply wrapperAt e.geometry (size os _) 1104 ⟨.jcc .ae 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1104
  all_goals try rfl

def inst1106 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst1106 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1106) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst1106 s) := by
  apply wrapperAt e.geometry (size os _) 1106 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1106
  all_goals try rfl

def inst1108 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst1108 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1108) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩] s (inst1108 s) := by
  apply wrapperAt e.geometry (size os _) 1108 ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1108
  all_goals try rfl

def inst1111 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+3) else {s with rip := s.rip+2}

theorem at_inst1111 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1111) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 3, 2⟩] s (inst1111 s) := by
  apply wrapperAt e.geometry (size os _) 1111 ⟨.jcc .ae 3, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1111
  all_goals try rfl

def inst1113 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rax},rip := s.rip+3}

theorem at_inst1113 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1113) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩] s (inst1113 s) := by
  apply wrapperAt e.geometry (size os _) 1113 ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1113
  all_goals try rfl

end Quic.StreamOut.X86_64
