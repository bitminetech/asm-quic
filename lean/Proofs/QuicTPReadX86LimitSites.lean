import Proofs.QuicTPReadX86IntegerField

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

def limitOp0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 1 s.flags,rip := s.rip+4}

theorem limitOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 640) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 1),4⟩] s (limitOp0 s) := by
  apply wrapperAt e.geometry (size os _) 640 ⟨.bin .cmp .q (.reg .rcx) (.imm 1),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp0
  all_goals try rfl

def limitOp1 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem limitOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 644) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 9,2⟩] s (limitOp1 s) := by
  apply wrapperAt e.geometry (size os _) 644 ⟨.jcc .ne 9,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp1
  all_goals try rfl

def limitOp2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 3 s.flags,rip := s.rip+4}

theorem limitOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 655) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 3),4⟩] s (limitOp2 s) := by
  apply wrapperAt e.geometry (size os _) 655 ⟨.bin .cmp .q (.reg .rcx) (.imm 3),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp2
  all_goals try rfl

def limitOp3 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+22) else {s with rip := s.rip+2}

theorem limitOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 659) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 22,2⟩] s (limitOp3 s) := by
  apply wrapperAt e.geometry (size os _) 659 ⟨.jcc .ne 22,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp3
  all_goals try rfl

def limitOp4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 4 s.flags,rip := s.rip+4}

theorem limitOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 683) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 4),4⟩] s (limitOp4 s) := by
  apply wrapperAt e.geometry (size os _) 683 ⟨.bin .cmp .q (.reg .rcx) (.imm 4),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp4
  all_goals try rfl

def limitOp5 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem limitOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 687) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 9,2⟩] s (limitOp5 s) := by
  apply wrapperAt e.geometry (size os _) 687 ⟨.jcc .ne 9,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp5
  all_goals try rfl

def limitOp6 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 5 s.flags,rip := s.rip+4}

theorem limitOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 698) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 5),4⟩] s (limitOp6 s) := by
  apply wrapperAt e.geometry (size os _) 698 ⟨.bin .cmp .q (.reg .rcx) (.imm 5),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp6
  all_goals try rfl

def limitOp7 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem limitOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 702) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 9,2⟩] s (limitOp7 s) := by
  apply wrapperAt e.geometry (size os _) 702 ⟨.jcc .ne 9,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp7
  all_goals try rfl

def limitOp8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 6 s.flags,rip := s.rip+4}

theorem limitOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 713) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 6),4⟩] s (limitOp8 s) := by
  apply wrapperAt e.geometry (size os _) 713 ⟨.bin .cmp .q (.reg .rcx) (.imm 6),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp8
  all_goals try rfl

def limitOp9 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem limitOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 717) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 9,2⟩] s (limitOp9 s) := by
  apply wrapperAt e.geometry (size os _) 717 ⟨.jcc .ne 9,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp9
  all_goals try rfl

def limitOp10 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 8 s.flags,rip := s.rip+4}

theorem limitOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 728) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 8),4⟩] s (limitOp10 s) := by
  apply wrapperAt e.geometry (size os _) 728 ⟨.bin .cmp .q (.reg .rcx) (.imm 8),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp10
  all_goals try rfl

def limitOp11 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+28) else {s with rip := s.rip+2}

theorem limitOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 732) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 28,2⟩] s (limitOp11 s) := by
  apply wrapperAt e.geometry (size os _) 732 ⟨.jcc .ne 28,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp11
  all_goals try rfl

def limitOp12 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 9 s.flags,rip := s.rip+4}

theorem limitOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 762) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 9),4⟩] s (limitOp12 s) := by
  apply wrapperAt e.geometry (size os _) 762 ⟨.bin .cmp .q (.reg .rcx) (.imm 9),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp12
  all_goals try rfl

def limitOp13 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+24) else {s with rip := s.rip+2}

theorem limitOpStep13 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 766) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 24,2⟩] s (limitOp13 s) := by
  apply wrapperAt e.geometry (size os _) 766 ⟨.jcc .ne 24,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp13
  all_goals try rfl

def limitOp14 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 10 s.flags,rip := s.rip+4}

theorem limitOpStep14 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 792) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 10),4⟩] s (limitOp14 s) := by
  apply wrapperAt e.geometry (size os _) 792 ⟨.bin .cmp .q (.reg .rcx) (.imm 10),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp14
  all_goals try rfl

def limitOp15 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+19) else {s with rip := s.rip+2}

theorem limitOpStep15 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 796) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 19,2⟩] s (limitOp15 s) := by
  apply wrapperAt e.geometry (size os _) 796 ⟨.jcc .ne 19,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp15
  all_goals try rfl

def limitOp16 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 11 s.flags,rip := s.rip+4}

theorem limitOpStep16 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 817) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 11),4⟩] s (limitOp16 s) := by
  apply wrapperAt e.geometry (size os _) 817 ⟨.bin .cmp .q (.reg .rcx) (.imm 11),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp16
  all_goals try rfl

def limitOp17 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+29) else {s with rip := s.rip+2}

theorem limitOpStep17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 821) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 29,2⟩] s (limitOp17 s) := by
  apply wrapperAt e.geometry (size os _) 821 ⟨.jcc .ne 29,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp17
  all_goals try rfl

def limitOp18 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 14 s.flags,rip := s.rip+4}

theorem limitOpStep18 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 852) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 14),4⟩] s (limitOp18 s) := by
  apply wrapperAt e.geometry (size os _) 852 ⟨.bin .cmp .q (.reg .rcx) (.imm 14),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp18
  all_goals try rfl

def limitOp19 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+446) else {s with rip := s.rip+6}

theorem limitOpStep19 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 856) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 446,6⟩] s (limitOp19 s) := by
  apply wrapperAt e.geometry (size os _) 856 ⟨.jcc .ne 446,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar limitOp19
  all_goals try rfl

end Quic.TPRead.X86_64
