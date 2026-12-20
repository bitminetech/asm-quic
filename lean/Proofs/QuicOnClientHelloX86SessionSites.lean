import Proofs.QuicOnClientHelloX86SessionLength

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

def inst243 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdx s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst243 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 243) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩] s (inst243 s) := by
  apply wrapperAt e.geometry (size os _) 243 ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst243
  all_goals try rfl

def inst246 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+2247) else {s with rip := s.rip+6}

theorem at_inst246 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 246) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 2247, 6⟩] s (inst246 s) := by
  apply wrapperAt e.geometry (size os _) 246 ⟨.jcc .ne 2247, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst246
  all_goals try rfl

def inst252 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 252) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) 252 ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst252
  all_goals try rfl

def inst255 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem at_inst255 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 255) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩] s (inst255 s) := by
  apply wrapperAt e.geometry (size os _) 255 ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst255
  all_goals try rfl

def inst258 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsi},rip := s.rip+3}

theorem at_inst258 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 258) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩] s (inst258 s) := by
  apply wrapperAt e.geometry (size os _) 258 ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst258
  all_goals try rfl

def inst261 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rdi},flags := Flags.sub .q s.regs.rcx s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst261 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 261) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩] s (inst261 s) := by
  apply wrapperAt e.geometry (size os _) 261 ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst261
  all_goals try rfl

def inst264 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+2194) else {s with rip := s.rip+6}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 264) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 2194, 6⟩] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) 264 ⟨.jcc .b 2194, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst264
  all_goals try rfl

def inst270 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 2 s.flags,rip := s.rip+4}

theorem at_inst270 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 270) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩] s (inst270 s) := by
  apply wrapperAt e.geometry (size os _) 270 ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst270
  all_goals try rfl

def inst274 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+2184) else {s with rip := s.rip+6}

theorem at_inst274 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 274) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 2184, 6⟩] s (inst274 s) := by
  apply wrapperAt e.geometry (size os _) 274 ⟨.jcc .b 2184, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst274
  all_goals try rfl

end Quic.OnClientHello.X86_64
