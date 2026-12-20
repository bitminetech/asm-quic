import Proofs.QuicOnClientHelloX86ReadHeader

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

def inst1075 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+72)},rip := s.rip+5}

theorem at_inst1075 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1075) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩] s (inst1075 s) := by
  apply wrapperAt e.geometry (size os _) 1075 ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1075
  all_goals try rfl

def inst1080 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 43 s.flags,rip := s.rip+4}

theorem at_inst1080 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1080) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 43), 4⟩] s (inst1080 s) := by
  apply wrapperAt e.geometry (size os _) 1080 ⟨.bin .cmp .q (.reg .r8) (.imm 43), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1080
  all_goals try rfl

def inst1084 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+55) else {s with rip := s.rip+2}

theorem at_inst1084 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1084) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 55, 2⟩] s (inst1084 s) := by
  apply wrapperAt e.geometry (size os _) 1084 ⟨.jcc .e 55, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1084
  all_goals try rfl

def inst1086 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 10 s.flags,rip := s.rip+4}

theorem at_inst1086 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1086) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 10), 4⟩] s (inst1086 s) := by
  apply wrapperAt e.geometry (size os _) 1086 ⟨.bin .cmp .q (.reg .r8) (.imm 10), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1086
  all_goals try rfl

def inst1090 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+285) else {s with rip := s.rip+6}

theorem at_inst1090 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1090) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 285, 6⟩] s (inst1090 s) := by
  apply wrapperAt e.geometry (size os _) 1090 ⟨.jcc .e 285, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1090
  all_goals try rfl

def inst1096 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 51 s.flags,rip := s.rip+4}

theorem at_inst1096 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1096) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 51), 4⟩] s (inst1096 s) := by
  apply wrapperAt e.geometry (size os _) 1096 ⟨.bin .cmp .q (.reg .r8) (.imm 51), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1096
  all_goals try rfl

def inst1100 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+553) else {s with rip := s.rip+6}

theorem at_inst1100 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1100) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 553, 6⟩] s (inst1100 s) := by
  apply wrapperAt e.geometry (size os _) 1100 ⟨.jcc .e 553, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1100
  all_goals try rfl

def inst1106 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 13 s.flags,rip := s.rip+4}

theorem at_inst1106 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1106) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 13), 4⟩] s (inst1106 s) := by
  apply wrapperAt e.geometry (size os _) 1106 ⟨.bin .cmp .q (.reg .r8) (.imm 13), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1106
  all_goals try rfl

def inst1110 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+995) else {s with rip := s.rip+6}

theorem at_inst1110 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1110) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 995, 6⟩] s (inst1110 s) := by
  apply wrapperAt e.geometry (size os _) 1110 ⟨.jcc .e 995, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1110
  all_goals try rfl

def inst1116 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 16 s.flags,rip := s.rip+4}

theorem at_inst1116 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1116) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 16), 4⟩] s (inst1116 s) := by
  apply wrapperAt e.geometry (size os _) 1116 ⟨.bin .cmp .q (.reg .r8) (.imm 16), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1116
  all_goals try rfl

def inst1120 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+1076) else {s with rip := s.rip+6}

theorem at_inst1120 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1120) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 1076, 6⟩] s (inst1120 s) := by
  apply wrapperAt e.geometry (size os _) 1120 ⟨.jcc .e 1076, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1120
  all_goals try rfl

def inst1126 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 57 s.flags,rip := s.rip+4}

theorem at_inst1126 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1126) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 57), 4⟩] s (inst1126 s) := by
  apply wrapperAt e.geometry (size os _) 1126 ⟨.bin .cmp .q (.reg .r8) (.imm 57), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1126
  all_goals try rfl

def inst1130 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+1146) else {s with rip := s.rip+6}

theorem at_inst1130 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1130) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 1146, 6⟩] s (inst1130 s) := by
  apply wrapperAt e.geometry (size os _) 1130 ⟨.jcc .e 1146, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1130
  all_goals try rfl

def inst1136 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-318))

theorem at_inst1136 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1136) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-318)), 5⟩] s (inst1136 s) := by
  apply wrapperAt e.geometry (size os _) 1136 ⟨.jmp (.rel (-318)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1136
  all_goals try rfl

end Quic.OnClientHello.X86_64
