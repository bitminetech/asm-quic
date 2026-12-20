import Proofs.QuicStreamFrameX86Check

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

def inst477 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+4)

theorem at_inst477 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 477) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 4), 2⟩] s (inst477 s) := by
  apply wrapperAt e.geometry (size os _) 477 ⟨.jmp (.rel 4), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst477
  all_goals try rfl

def inst479 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst479 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 479) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst479 s) := by
  apply wrapperAt e.geometry (size os _) 479 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst479
  all_goals try rfl

def inst481 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst481 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 481) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (inst481 s) := by
  apply wrapperAt e.geometry (size os _) 481 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst481
  all_goals try rfl

def inst483 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.r14 s.regs.rax,rip := s.rip+3}

theorem at_inst483 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 483) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩] s (inst483 s) := by
  apply wrapperAt e.geometry (size os _) 483 ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst483
  all_goals try rfl

def inst486 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+8) s.regs.rdx,rip := s.rip+4}

theorem at_inst486 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 486) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .rdx), 4⟩] s (inst486 s) := by
  apply wrapperAt e.geometry (size os _) 486 ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .rdx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst486
  all_goals try rfl

def inst490 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst490 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 490) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst490 s) := by
  apply wrapperAt e.geometry (size os _) 490 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst490
  all_goals try rfl

def inst492 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+12)

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 492) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 12), 2⟩] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) 492 ⟨.jmp (.rel 12), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst492
  all_goals try rfl

def inst494 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1},rip := s.rip+5}

theorem at_inst494 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 494) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 1), 5⟩] s (inst494 s) := by
  apply wrapperAt e.geometry (size os _) 494 ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst494
  all_goals try rfl

def inst499 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+5)

theorem at_inst499 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 499) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 5), 2⟩] s (inst499 s) := by
  apply wrapperAt e.geometry (size os _) 499 ⟨.jmp (.rel 5), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst499
  all_goals try rfl

def inst501 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 2},rip := s.rip+5}

theorem at_inst501 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 501) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 2), 5⟩] s (inst501 s) := by
  apply wrapperAt e.geometry (size os _) 501 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst501
  all_goals try rfl

end Quic.StreamFrame.X86_64
