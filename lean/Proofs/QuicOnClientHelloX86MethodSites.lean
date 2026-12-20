import Proofs.QuicOnClientHelloX86Suites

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

def inst522 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst522 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 522) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst522 s) := by
  apply wrapperAt e.geometry (size os _) 522 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst522
  all_goals try rfl

def inst525 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem at_inst525 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 525) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩] s (inst525 s) := by
  apply wrapperAt e.geometry (size os _) 525 ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst525
  all_goals try rfl

def inst528 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi s.regs.rsi s.flags,rip := s.rip+3}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 528) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) 528 ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst528
  all_goals try rfl

def inst531 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+1927) else {s with rip := s.rip+6}

theorem at_inst531 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 531) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 1927, 6⟩] s (inst531 s) := by
  apply wrapperAt e.geometry (size os _) 531 ⟨.jcc .ae 1927, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst531
  all_goals try rfl

def inst600 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 1 s.flags,rip := s.rip+4}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 600) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 1), 4⟩] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) 600 ⟨.bin .cmp .q (.reg .rdx) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst600
  all_goals try rfl

def inst604 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+1861) else {s with rip := s.rip+6}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 604) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 1861, 6⟩] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) 604 ⟨.jcc .ne 1861, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst604
  all_goals try rfl

def inst610 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem at_inst610 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 610) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (inst610 s) := by
  apply wrapperAt e.geometry (size os _) 610 ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst610
  all_goals try rfl

def inst613 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem at_inst613 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 613) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩] s (inst613 s) := by
  apply wrapperAt e.geometry (size os _) 613 ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst613
  all_goals try rfl

def inst616 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi s.regs.rsi s.flags,rip := s.rip+3}

theorem at_inst616 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 616) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩] s (inst616 s) := by
  apply wrapperAt e.geometry (size os _) 616 ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst616
  all_goals try rfl

def inst619 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+1839) else {s with rip := s.rip+6}

theorem at_inst619 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 619) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 1839, 6⟩] s (inst619 s) := by
  apply wrapperAt e.geometry (size os _) 619 ⟨.jcc .ae 1839, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst619
  all_goals try rfl

def inst688 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdx s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst688 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 688) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩] s (inst688 s) := by
  apply wrapperAt e.geometry (size os _) 688 ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst688
  all_goals try rfl

def inst691 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+1774) else {s with rip := s.rip+6}

theorem at_inst691 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 691) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 1774, 6⟩] s (inst691 s) := by
  apply wrapperAt e.geometry (size os _) 691 ⟨.jcc .ne 1774, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst691
  all_goals try rfl

def inst697 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem at_inst697 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 697) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (inst697 s) := by
  apply wrapperAt e.geometry (size os _) 697 ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst697
  all_goals try rfl

def inst700 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 700) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) 700 ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst700
  all_goals try rfl

def inst703 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsi},rip := s.rip+3}

theorem at_inst703 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 703) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩] s (inst703 s) := by
  apply wrapperAt e.geometry (size os _) 703 ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst703
  all_goals try rfl

def inst706 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rdi},flags := Flags.sub .q s.regs.rcx s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst706 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 706) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩] s (inst706 s) := by
  apply wrapperAt e.geometry (size os _) 706 ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst706
  all_goals try rfl

def inst709 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+1749) else {s with rip := s.rip+6}

theorem at_inst709 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 709) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 1749, 6⟩] s (inst709 s) := by
  apply wrapperAt e.geometry (size os _) 709 ⟨.jcc .b 1749, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst709
  all_goals try rfl

def inst715 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 2 s.flags,rip := s.rip+4}

theorem at_inst715 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 715) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩] s (inst715 s) := by
  apply wrapperAt e.geometry (size os _) 715 ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst715
  all_goals try rfl

def inst719 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+1739) else {s with rip := s.rip+6}

theorem at_inst719 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 719) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 1739, 6⟩] s (inst719 s) := by
  apply wrapperAt e.geometry (size os _) 719 ⟨.jcc .b 1739, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst719
  all_goals try rfl

end Quic.OnClientHello.X86_64
