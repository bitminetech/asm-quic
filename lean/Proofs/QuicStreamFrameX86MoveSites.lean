import Proofs.QuicStreamFrameX86Epilogue

namespace Quic.StreamFrame.X86_64

open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi},rip := s.rip+3}

theorem at_inst17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 17) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (inst17 s) := by
  apply wrapperAt e.geometry (size os _) 17 ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst17
  all_goals try rfl

def inst20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi},rip := s.rip+3}

theorem at_inst20 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 20) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩] s (inst20 s) := by
  apply wrapperAt e.geometry (size os _) 20 ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst20
  all_goals try rfl

def inst23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rdx},rip := s.rip+3}

theorem at_inst23 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩] s (inst23 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst23
  all_goals try rfl

def inst26 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rcx},rip := s.rip+3}

theorem at_inst26 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 26) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩] s (inst26 s) := by
  apply wrapperAt e.geometry (size os _) 26 ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst26
  all_goals try rfl

def inst29 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r8},rip := s.rip+3}

theorem at_inst29 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 29) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩] s (inst29 s) := by
  apply wrapperAt e.geometry (size os _) 29 ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst29
  all_goals try rfl

def inst32 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.regs.r9},rip := s.rip+3}

theorem at_inst32 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 32) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r14) (.reg .r9), 3⟩] s (inst32 s) := by
  apply wrapperAt e.geometry (size os _) 32 ⟨.mov .q (.reg .r14) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst32
  all_goals try rfl

end Quic.StreamFrame.X86_64
