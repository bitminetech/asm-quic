import Proofs.QuicOnClientHelloX86Legacy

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

def inst135 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 771 s.flags,rip := s.rip+7}

theorem at_inst135 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 135) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 771), 7⟩] s (inst135 s) := by
  apply wrapperAt e.geometry (size os _) 135 ⟨.bin .cmp .q (.reg .rdx) (.imm 771), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst135
  all_goals try rfl

def inst142 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+2323) else {s with rip := s.rip+6}

theorem at_inst142 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 142) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 2323, 6⟩] s (inst142 s) := by
  apply wrapperAt e.geometry (size os _) 142 ⟨.jcc .ne 2323, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst142
  all_goals try rfl

def inst148 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13},rip := s.rip+3}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 148) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) 148 ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst148
  all_goals try rfl

def inst151 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst151 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 151) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst151 s) := by
  apply wrapperAt e.geometry (size os _) 151 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst151
  all_goals try rfl

def inst154 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 32 s.flags,rip := s.rip+4}

theorem at_inst154 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 154) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩] s (inst154 s) := by
  apply wrapperAt e.geometry (size os _) 154 ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst154
  all_goals try rfl

def inst158 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+2300) else {s with rip := s.rip+6}

theorem at_inst158 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 158) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 2300, 6⟩] s (inst158 s) := by
  apply wrapperAt e.geometry (size os _) 158 ⟨.jcc .b 2300, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst158
  all_goals try rfl

def inst164 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax+32},rip := s.rip+4}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 164) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rax, disp := 32}, 4⟩] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) 164 ⟨.lea .q .rdi {base := some .rax, disp := 32}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst164
  all_goals try rfl

def inst168 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 168) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) 168 ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst168
  all_goals try rfl

def inst171 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi s.regs.rsi s.flags,rip := s.rip+3}

theorem at_inst171 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 171) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩] s (inst171 s) := by
  apply wrapperAt e.geometry (size os _) 171 ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst171
  all_goals try rfl

def inst174 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+2284) else {s with rip := s.rip+6}

theorem at_inst174 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 174) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 2284, 6⟩] s (inst174 s) := by
  apply wrapperAt e.geometry (size os _) 174 ⟨.jcc .ae 2284, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst174
  all_goals try rfl

end Quic.OnClientHello.X86_64
