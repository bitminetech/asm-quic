import Proofs.QuicTPReadX86Store

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def boundOp0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 1200 s.flags,rip := s.rip+7}

theorem boundOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 661) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 1200),7⟩] s (boundOp0 s) := by
  apply wrapperAt e.geometry (size os _) 661 ⟨.bin .cmp .q (.reg .rdx) (.imm 1200),7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp0
  all_goals try rfl

def boundOp1 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+767) else {s with rip := s.rip+6}

theorem boundOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 668) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 767,6⟩] s (boundOp1 s) := by
  apply wrapperAt e.geometry (size os _) 668 ⟨.jcc .b 767,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp1
  all_goals try rfl

def boundOp2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1152921504606846976},rip := s.rip+10}

theorem boundOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 734) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.imm 1152921504606846976),10⟩] s (boundOp2 s) := by
  apply wrapperAt e.geometry (size os _) 734 ⟨.mov .q (.reg .rax) (.imm 1152921504606846976),10⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp2
  all_goals try rfl

def boundOp3 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.rax s.flags,rip := s.rip+3}

theorem boundOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 744) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩] s (boundOp3 s) := by
  apply wrapperAt e.geometry (size os _) 744 ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp3
  all_goals try rfl

def boundOp4 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+688) else {s with rip := s.rip+6}

theorem boundOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 747) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 688,6⟩] s (boundOp4 s) := by
  apply wrapperAt e.geometry (size os _) 747 ⟨.jcc .a 688,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp4
  all_goals try rfl

def boundOp5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1152921504606846976},rip := s.rip+10}

theorem boundOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 768) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.imm 1152921504606846976),10⟩] s (boundOp5 s) := by
  apply wrapperAt e.geometry (size os _) 768 ⟨.mov .q (.reg .rax) (.imm 1152921504606846976),10⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp5
  all_goals try rfl

def boundOp6 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.rax s.flags,rip := s.rip+3}

theorem boundOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 778) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩] s (boundOp6 s) := by
  apply wrapperAt e.geometry (size os _) 778 ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp6
  all_goals try rfl

def boundOp7 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+654) else {s with rip := s.rip+6}

theorem boundOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 781) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 654,6⟩] s (boundOp7 s) := by
  apply wrapperAt e.geometry (size os _) 781 ⟨.jcc .a 654,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp7
  all_goals try rfl

def boundOp8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 20 s.flags,rip := s.rip+4}

theorem boundOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 798) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 20),4⟩] s (boundOp8 s) := by
  apply wrapperAt e.geometry (size os _) 798 ⟨.bin .cmp .q (.reg .rdx) (.imm 20),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp8
  all_goals try rfl

def boundOp9 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+633) else {s with rip := s.rip+6}

theorem boundOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 802) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 633,6⟩] s (boundOp9 s) := by
  apply wrapperAt e.geometry (size os _) 802 ⟨.jcc .a 633,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp9
  all_goals try rfl

def boundOp10 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 16384 s.flags,rip := s.rip+7}

theorem boundOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 823) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 16384),7⟩] s (boundOp10 s) := by
  apply wrapperAt e.geometry (size os _) 823 ⟨.bin .cmp .q (.reg .rdx) (.imm 16384),7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp10
  all_goals try rfl

def boundOp11 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+605) else {s with rip := s.rip+6}

theorem boundOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 830) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 605,6⟩] s (boundOp11 s) := by
  apply wrapperAt e.geometry (size os _) 830 ⟨.jcc .ae 605,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp11
  all_goals try rfl

def boundOp12 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 2 s.flags,rip := s.rip+4}

theorem boundOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 862) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 2),4⟩] s (boundOp12 s) := by
  apply wrapperAt e.geometry (size os _) 862 ⟨.bin .cmp .q (.reg .rdx) (.imm 2),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp12
  all_goals try rfl

def boundOp13 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+569) else {s with rip := s.rip+6}

theorem boundOpStep13 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 866) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 569,6⟩] s (boundOp13 s) := by
  apply wrapperAt e.geometry (size os _) 866 ⟨.jcc .b 569,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp13
  all_goals try rfl

def boundOp14 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+516)

theorem boundOpStep14 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 787) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 516),5⟩] s (boundOp14 s) := by
  apply wrapperAt e.geometry (size os _) 787 ⟨.jmp (.rel 516),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp14
  all_goals try rfl

def boundOp15 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rdx := (Value.imulPair .q s.regs.rdx 1000).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rdx 1000) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+7}

theorem boundOpStep15 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 836) :
    Path engine os.profile a.b [observe s ⟨.imulr .q .rdx (.reg .rdx) (some 1000),7⟩] s (boundOp15 s) := by
  apply wrapperAt e.geometry (size os _) 836 ⟨.imulr .q .rdx (.reg .rdx) (some 1000),7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar boundOp15
  all_goals try rfl

end Quic.TPRead.X86_64
