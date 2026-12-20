import Proofs.QuicStreamOutX86FlowControl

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

def inst1116 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst1116 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1116) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩] s (inst1116 s) := by
  apply wrapperAt e.geometry (size os _) 1116 ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1116
  all_goals try rfl

def inst1118 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+48)},rip := s.rip+4}

theorem at_inst1118 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1118) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩] s (inst1118 s) := by
  apply wrapperAt e.geometry (size os _) 1118 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1118
  all_goals try rfl

def inst1122 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 16) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst1122 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1122) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 16), 2⟩] s (inst1122 s) := by
  apply wrapperAt e.geometry (size os _) 1122 ⟨.bin .test .b (.reg .rax) (.imm 16), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1122
  all_goals try rfl

def inst1124 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+15) else {s with rip := s.rip+2}

theorem at_inst1124 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1124) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 15, 2⟩] s (inst1124 s) := by
  apply wrapperAt e.geometry (size os _) 1124 ⟨.jcc .e 15, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1124
  all_goals try rfl

def inst1126 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 32) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst1126 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1126) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 32), 2⟩] s (inst1126 s) := by
  apply wrapperAt e.geometry (size os _) 1126 ⟨.bin .test .b (.reg .rax) (.imm 32), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1126
  all_goals try rfl

def inst1128 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+11) else {s with rip := s.rip+2}

theorem at_inst1128 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1128) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 11, 2⟩] s (inst1128 s) := by
  apply wrapperAt e.geometry (size os _) 1128 ⟨.jcc .ne 11, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1128
  all_goals try rfl

def inst1130 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r8+s.regs.rdx},rip := s.rip+4}

theorem at_inst1130 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1130) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .r8, index := some .rdx}, 4⟩] s (inst1130 s) := by
  apply wrapperAt e.geometry (size os _) 1130 ⟨.lea .q .rcx {base := some .r8, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1130
  all_goals try rfl

def inst1134 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.r9 s.flags,rip := s.rip+3}

theorem at_inst1134 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1134) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩] s (inst1134 s) := by
  apply wrapperAt e.geometry (size os _) 1134 ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1134
  all_goals try rfl

def inst1137 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := Value.writeView .b s.regs.rsi (if Cc.e.eval s.flags then 1 else 0)},rip := s.rip+4}

theorem at_inst1137 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1137) :
    Path engine os.profile a.b [observe s ⟨.setcc .e (.reg .rsi), 4⟩] s (inst1137 s) := by
  apply wrapperAt e.geometry (size os _) 1137 ⟨.setcc .e (.reg .rsi), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1137
  all_goals try rfl

def inst1141 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rsi s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst1141 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1141) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩] s (inst1141 s) := by
  apply wrapperAt e.geometry (size os _) 1141 ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1141
  all_goals try rfl

def inst1144 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem at_inst1144 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1144) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 9, 2⟩] s (inst1144 s) := by
  apply wrapperAt e.geometry (size os _) 1144 ⟨.jcc .ne 9, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1144
  all_goals try rfl

def inst1146 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdx s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst1146 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1146) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩] s (inst1146 s) := by
  apply wrapperAt e.geometry (size os _) 1146 ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1146
  all_goals try rfl

def inst1149 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+184) else {s with rip := s.rip+6}

theorem at_inst1149 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1149) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 184, 6⟩] s (inst1149 s) := by
  apply wrapperAt e.geometry (size os _) 1149 ⟨.jcc .e 184, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1149
  all_goals try rfl

def inst1155 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r8},rip := s.rip+3}

theorem at_inst1155 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1155) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r8), 3⟩] s (inst1155 s) := by
  apply wrapperAt e.geometry (size os _) 1155 ⟨.mov .q (.reg .rdi) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1155
  all_goals try rfl

def inst1158 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 2},rip := s.rip+5}

theorem at_inst1158 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1158) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 2), 5⟩] s (inst1158 s) := by
  apply wrapperAt e.geometry (size os _) 1158 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1158
  all_goals try rfl

end Quic.StreamOut.X86_64
