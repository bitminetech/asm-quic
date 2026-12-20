import Proofs.QuicOnClientHelloX86CopyAll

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

def inst2111 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r12},rip := s.rip+3}

theorem at_inst2111 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2111) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩] s (inst2111 s) := by
  apply wrapperAt e.geometry (size os _) 2111 ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2111
  all_goals try rfl

def inst2114 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst2114 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2114) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩] s (inst2114 s) := by
  apply wrapperAt e.geometry (size os _) 2114 ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2114
  all_goals try rfl

def inst2117 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+341) else {s with rip := s.rip+6}

theorem at_inst2117 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2117) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 341, 6⟩] s (inst2117 s) := by
  apply wrapperAt e.geometry (size os _) 2117 ⟨.jcc .b 341, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2117
  all_goals try rfl

def inst2123 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst2123 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2123) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst2123 s) := by
  apply wrapperAt e.geometry (size os _) 2123 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2123
  all_goals try rfl

def inst2126 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 4080 s.flags,rip := s.rip+7}

theorem at_inst2126 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2126) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 4080), 7⟩] s (inst2126 s) := by
  apply wrapperAt e.geometry (size os _) 2126 ⟨.bin .cmp .q (.reg .rcx) (.imm 4080), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2126
  all_goals try rfl

def inst2133 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+325) else {s with rip := s.rip+6}

theorem at_inst2133 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2133) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 325, 6⟩] s (inst2133 s) := by
  apply wrapperAt e.geometry (size os _) 2133 ⟨.jcc .a 325, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2133
  all_goals try rfl

def inst2202 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r12},rip := s.rip+3}

theorem at_inst2202 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2202) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩] s (inst2202 s) := by
  apply wrapperAt e.geometry (size os _) 2202 ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2202
  all_goals try rfl

def inst2205 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst2205 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2205) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst2205 s) := by
  apply wrapperAt e.geometry (size os _) 2205 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2205
  all_goals try rfl

def inst2208 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 4080 s.flags,rip := s.rip+7}

theorem at_inst2208 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2208) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 4080), 7⟩] s (inst2208 s) := by
  apply wrapperAt e.geometry (size os _) 2208 ⟨.bin .cmp .q (.reg .rcx) (.imm 4080), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2208
  all_goals try rfl

def inst2215 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+243) else {s with rip := s.rip+6}

theorem at_inst2215 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2215) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 243, 6⟩] s (inst2215 s) := by
  apply wrapperAt e.geometry (size os _) 2215 ⟨.jcc .a 243, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2215
  all_goals try rfl

end Quic.OnClientHello.X86_64
