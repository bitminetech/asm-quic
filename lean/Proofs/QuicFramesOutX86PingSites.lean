import Proofs.QuicFramesOutX86WritePing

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

def inst1029 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 2 s.flags,rip := s.rip+4}

theorem at_inst1029 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1029) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩] s (inst1029 s) := by
  apply wrapperAt e.geometry (size os _) 1029 ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1029
  all_goals try rfl

def inst1033 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+82) else {s with rip := s.rip+2}

theorem at_inst1033 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1033) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 82, 2⟩] s (inst1033 s) := by
  apply wrapperAt e.geometry (size os _) 1033 ⟨.jcc .ne 82, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1033
  all_goals try rfl

def inst1035 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 2 s.flags,rip := s.rip+5}

theorem at_inst1035 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1035) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx,disp := 8}) (.imm 2), 5⟩] s (inst1035 s) := by
  apply wrapperAt e.geometry (size os _) 1035 ⟨.bin .cmp .q (.mem {base := some .rbx,disp := 8}) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1035
  all_goals try rfl

def inst1040 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+75) else {s with rip := s.rip+2}

theorem at_inst1040 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1040) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 75, 2⟩] s (inst1040 s) := by
  apply wrapperAt e.geometry (size os _) 1040 ⟨.jcc .ne 75, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1040
  all_goals try rfl

def inst1117 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.rsp},rip := s.rip+4}

theorem at_inst1117 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1117) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩] s (inst1117 s) := by
  apply wrapperAt e.geometry (size os _) 1117 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1117
  all_goals try rfl

def inst1121 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rax+40) &&& 2) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst1121 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1121) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rax, disp := 40}) (.imm 2), 8⟩] s (inst1121 s) := by
  apply wrapperAt e.geometry (size os _) 1121 ⟨.bin .test .q (.mem {base := some .rax, disp := 40}) (.imm 2), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1121
  all_goals try rfl

def inst1129 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+107) else {s with rip := s.rip+2}

theorem at_inst1129 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1129) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 107, 2⟩] s (inst1129 s) := by
  apply wrapperAt e.geometry (size os _) 1129 ⟨.jcc .ne 107, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1129
  all_goals try rfl

def inst1131 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.r14+0) &&& 8) s.undefBit.1 s.flags,rip := s.rip+7}

theorem at_inst1131 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1131) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .r14, disp := 0}) (.imm 8), 7⟩] s (inst1131 s) := by
  apply wrapperAt e.geometry (size os _) 1131 ⟨.bin .test .q (.mem {base := some .r14, disp := 0}) (.imm 8), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1131
  all_goals try rfl

def inst1138 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+16) else {s with rip := s.rip+2}

theorem at_inst1138 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1138) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 16, 2⟩] s (inst1138 s) := by
  apply wrapperAt e.geometry (size os _) 1138 ⟨.jcc .ne 16, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1138
  all_goals try rfl

def inst1140 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 2 s.flags,rip := s.rip+4}

theorem at_inst1140 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1140) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩] s (inst1140 s) := by
  apply wrapperAt e.geometry (size os _) 1140 ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1140
  all_goals try rfl

def inst1144 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+96) else {s with rip := s.rip+2}

theorem at_inst1144 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1144) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 96, 2⟩] s (inst1144 s) := by
  apply wrapperAt e.geometry (size os _) 1144 ⟨.jcc .ne 96, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1144
  all_goals try rfl

def inst1146 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 8192) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst1146 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1146) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8192), 8⟩] s (inst1146 s) := by
  apply wrapperAt e.geometry (size os _) 1146 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8192), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1146
  all_goals try rfl

def inst1154 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+86) else {s with rip := s.rip+2}

theorem at_inst1154 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1154) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 86, 2⟩] s (inst1154 s) := by
  apply wrapperAt e.geometry (size os _) 1154 ⟨.jcc .e 86, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1154
  all_goals try rfl

def inst1156 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst1156 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1156) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩] s (inst1156 s) := by
  apply wrapperAt e.geometry (size os _) 1156 ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1156
  all_goals try rfl

def inst1159 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+81) else {s with rip := s.rip+2}

theorem at_inst1159 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1159) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 81, 2⟩] s (inst1159 s) := by
  apply wrapperAt e.geometry (size os _) 1159 ⟨.jcc .ae 81, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1159
  all_goals try rfl

end Quic.FramesOut.X86_64
