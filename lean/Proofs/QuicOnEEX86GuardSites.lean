import Proofs.QuicOnEEX86Epilogue

namespace Quic.OnEE.X86_64

open X86
open Quic.Baseline Quic.OnEE.Registered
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

def inst25 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsi},rip := s.rip+3}

theorem at_inst25 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 25) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩] s (inst25 s) := by
  apply wrapperAt e.geometry (size os _) 25 ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst25
  all_goals try rfl

def inst28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rdi},flags := Flags.sub .q s.regs.rcx s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst28 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 28) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩] s (inst28 s) := by
  apply wrapperAt e.geometry (size os _) 28 ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst28
  all_goals try rfl

def inst31 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+511) else {s with rip := s.rip+6}

theorem at_inst31 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 31) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 511, 6⟩] s (inst31 s) := by
  apply wrapperAt e.geometry (size os _) 31 ⟨.jcc .b 511, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst31
  all_goals try rfl

def inst37 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 2 s.flags,rip := s.rip+4}

theorem at_inst37 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 37) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩] s (inst37 s) := by
  apply wrapperAt e.geometry (size os _) 37 ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst37
  all_goals try rfl

def inst41 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+501) else {s with rip := s.rip+6}

theorem at_inst41 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 41) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 501, 6⟩] s (inst41 s) := by
  apply wrapperAt e.geometry (size os _) 41 ⟨.jcc .b 501, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst41
  all_goals try rfl

def inst548 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 306},rip := s.rip+5}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 548) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 306), 5⟩] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) 548 ⟨.mov .d (.reg .rax) (.imm 306), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst548
  all_goals try rfl

def inst555 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 376},rip := s.rip+5}

theorem at_inst555 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 555) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 376), 5⟩] s (inst555 s) := by
  apply wrapperAt e.geometry (size os _) 555 ⟨.mov .d (.reg .rax) (.imm 376), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst555
  all_goals try rfl

def inst562 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 365},rip := s.rip+5}

theorem at_inst562 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 562) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 365), 5⟩] s (inst562 s) := by
  apply wrapperAt e.geometry (size os _) 562 ⟨.mov .d (.reg .rax) (.imm 365), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst562
  all_goals try rfl

def inst553 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+12)

theorem at_inst553 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 553) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 12), 2⟩] s (inst553 s) := by
  apply wrapperAt e.geometry (size os _) 553 ⟨.jmp (.rel 12), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst553
  all_goals try rfl

def inst560 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+5)

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 560) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 5), 2⟩] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) 560 ⟨.jmp (.rel 5), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst560
  all_goals try rfl

end Quic.OnEE.X86_64
