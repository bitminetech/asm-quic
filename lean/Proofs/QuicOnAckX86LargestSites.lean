import Proofs.QuicOnAckX86Prologue

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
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

def inst97 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+104))},rip := s.rip+5}

theorem at_inst97 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 97) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩] s (inst97 s) := by
  apply wrapperAt e.geometry (size os _) 97 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst97
  all_goals try rfl

def inst102 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rbx+s.regs.rax)},rip := s.rip+4}

theorem at_inst102 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 102) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (inst102 s) := by
  apply wrapperAt e.geometry (size os _) 102 ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst102
  all_goals try rfl

def inst106 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rax,rip := s.rip+5}

theorem at_inst106 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 106) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (inst106 s) := by
  apply wrapperAt e.geometry (size os _) 106 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst106
  all_goals try rfl

def inst111 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.r12+8))},rip := s.rip+5}

theorem at_inst111 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 111) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 8}), 5⟩] s (inst111 s) := by
  apply wrapperAt e.geometry (size os _) 111 ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst111
  all_goals try rfl

def inst116 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.mem.readSize .q (s.regs.rax+16))},rip := s.rip+4}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 116) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 16}), 4⟩] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) 116 ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst116
  all_goals try rfl

def inst120 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (-1) s.flags,rip := s.rip+4}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 120) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) 120 ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst120
  all_goals try rfl

def inst124 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+31) else {s with rip := s.rip+2}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 124) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 31, 2⟩] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) 124 ⟨.jcc .ne 31, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst124
  all_goals try rfl

def inst126 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 1 s.flags,rip := s.rip+4}

theorem at_inst126 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 126) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩] s (inst126 s) := by
  apply wrapperAt e.geometry (size os _) 126 ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst126
  all_goals try rfl

def inst130 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem at_inst130 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 130) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 30, 2⟩] s (inst130 s) := by
  apply wrapperAt e.geometry (size os _) 130 ⟨.jcc .ne 30, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst130
  all_goals try rfl

def inst132 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 132) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) 132 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst132
  all_goals try rfl

def inst137 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+23) else {s with rip := s.rip+2}

theorem at_inst137 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 137) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 23, 2⟩] s (inst137 s) := by
  apply wrapperAt e.geometry (size os _) 137 ⟨.jcc .ne 23, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst137
  all_goals try rfl

def inst139 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 8) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst139 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 139) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩] s (inst139 s) := by
  apply wrapperAt e.geometry (size os _) 139 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst139
  all_goals try rfl

def inst147 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+13) else {s with rip := s.rip+2}

theorem at_inst147 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 147) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 13, 2⟩] s (inst147 s) := by
  apply wrapperAt e.geometry (size os _) 147 ⟨.jcc .ne 13, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst147
  all_goals try rfl

def inst149 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 8),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rsp+16)) ||| 8) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst149 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 149) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 8), 6⟩] s (inst149 s) := by
  apply wrapperAt e.geometry (size os _) 149 ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 8), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst149
  all_goals try rfl

def inst155 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+5)

theorem at_inst155 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 155) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 5), 2⟩] s (inst155 s) := by
  apply wrapperAt e.geometry (size os _) 155 ⟨.jmp (.rel 5), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst155
  all_goals try rfl

def inst157 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst157 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 157) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst157 s) := by
  apply wrapperAt e.geometry (size os _) 157 ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst157
  all_goals try rfl

def inst160 (s : Cpu) : Cpu :=
  if Cc.be.eval s.flags then s.setRipChecked (s.rip+2+4) else {s with rip := s.rip+2}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 160) :
    Path engine os.profile a.b [observe s ⟨.jcc .be 4, 2⟩] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) 160 ⟨.jcc .be 4, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst160
  all_goals try rfl

def inst162 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+16) s.regs.rcx,rip := s.rip+4}

theorem at_inst162 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 162) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩] s (inst162 s) := by
  apply wrapperAt e.geometry (size os _) 162 ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst162
  all_goals try rfl

end Quic.OnAck.X86_64
