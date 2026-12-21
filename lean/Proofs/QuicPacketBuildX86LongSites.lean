import Proofs.QuicPacketBuildX86Short

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst130 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 195},rip := s.rip+5}

theorem at_inst130 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 130) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 195), 5⟩] s (inst130 s) := by
  apply wrapperAt e.geometry (size os _) 130 ⟨.mov .d (.reg .rax) (.imm 195), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst130
  all_goals try rfl

def inst135 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 1 s.flags,rip := s.rip+4}

theorem at_inst135 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 135) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩] s (inst135 s) := by
  apply wrapperAt e.geometry (size os _) 135 ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst135
  all_goals try rfl

def inst139 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+5) else {s with rip := s.rip+2}

theorem at_inst139 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 139) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 5, 2⟩] s (inst139 s) := by
  apply wrapperAt e.geometry (size os _) 139 ⟨.jcc .ne 5, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst139
  all_goals try rfl

def inst141 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 227},rip := s.rip+5}

theorem at_inst141 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 141) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 227), 5⟩] s (inst141 s) := by
  apply wrapperAt e.geometry (size os _) 141 ⟨.mov .d (.reg .rax) (.imm 227), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst141
  all_goals try rfl

def inst146 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.rdi (Value.trunc .b s.regs.rax),rip := s.rip+2}

theorem at_inst146 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 146) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩] s (inst146 s) := by
  apply wrapperAt e.geometry (size os _) 146 ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst146
  all_goals try rfl

def inst148 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rdi+1) 16777216,rip := s.rip+7}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 148) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.mem {base := some .rdi, disp := 1}) (.imm 16777216), 7⟩] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) 148 ⟨.mov .d (.mem {base := some .rdi, disp := 1}) (.imm 16777216), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst148
  all_goals try rfl

def inst155 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbx+104)},rip := s.rip+4}

theorem at_inst155 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 155) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 104}), 4⟩] s (inst155 s) := by
  apply wrapperAt e.geometry (size os _) 155 ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 104}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst155
  all_goals try rfl

def inst159 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rdi+5) (Value.trunc .b s.regs.rdx),rip := s.rip+3}

theorem at_inst159 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 159) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rdi, disp := 5}) (.reg .rdx), 3⟩] s (inst159 s) := by
  apply wrapperAt e.geometry (size os _) 159 ⟨.mov .b (.mem {base := some .rdi, disp := 5}) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst159
  all_goals try rfl

def inst162 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+6},flags := Flags.add .q s.regs.rdi 6 s.flags,rip := s.rip+4}

theorem at_inst162 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 162) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rdi) (.imm 6), 4⟩] s (inst162 s) := by
  apply wrapperAt e.geometry (size os _) 162 ⟨.bin .add .q (.reg .rdi) (.imm 6), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst162
  all_goals try rfl

def inst166 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx+112},rip := s.rip+4}

theorem at_inst166 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 166) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 112}, 4⟩] s (inst166 s) := by
  apply wrapperAt e.geometry (size os _) 166 ⟨.lea .q .rsi {base := some .rbx, disp := 112}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst166
  all_goals try rfl

def inst170 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst170 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 170) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst170 s) := by
  apply wrapperAt e.geometry (size os _) 170 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst170
  all_goals try rfl

def inst175 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst175 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 175) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst175 s) := by
  apply wrapperAt e.geometry (size os _) 175 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst175
  all_goals try rfl

def inst178 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.rax 8,rip := s.rip+3}

theorem at_inst178 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 178) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rax}) (.imm 8), 3⟩] s (inst178 s) := by
  apply wrapperAt e.geometry (size os _) 178 ⟨.mov .b (.mem {base := some .rax}) (.imm 8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst178
  all_goals try rfl

def inst181 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbx+96)},rip := s.rip+4}

theorem at_inst181 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 181) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 96}), 4⟩] s (inst181 s) := by
  apply wrapperAt e.geometry (size os _) 181 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 96}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst181
  all_goals try rfl

def inst185 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+1) s.regs.rcx,rip := s.rip+4}

theorem at_inst185 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 185) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rax, disp := 1}) (.reg .rcx), 4⟩] s (inst185 s) := by
  apply wrapperAt e.geometry (size os _) 185 ⟨.mov .q (.mem {base := some .rax, disp := 1}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst185
  all_goals try rfl

def inst189 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+9},flags := Flags.add .q s.regs.rax 9 s.flags,rip := s.rip+4}

theorem at_inst189 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 189) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.imm 9), 4⟩] s (inst189 s) := by
  apply wrapperAt e.geometry (size os _) 189 ⟨.bin .add .q (.reg .rax) (.imm 9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst189
  all_goals try rfl

def inst193 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst193 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 193) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst193 s) := by
  apply wrapperAt e.geometry (size os _) 193 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst193
  all_goals try rfl

end Quic.PacketBuild.X86_64
