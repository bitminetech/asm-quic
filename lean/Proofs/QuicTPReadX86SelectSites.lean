import Proofs.QuicTPReadX86Mark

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

def selectOp0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rcx s.undefBit.1 s.flags,rip := s.rip+3}

theorem selectOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 445) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩] s (selectOp0 s) := by
  apply wrapperAt e.geometry (size os _) 445 ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp0
  all_goals try rfl

def selectOp1 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+427) else {s with rip := s.rip+6}

theorem selectOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 448) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 427,6⟩] s (selectOp1 s) := by
  apply wrapperAt e.geometry (size os _) 448 ⟨.jcc .e 427,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp1
  all_goals try rfl

def selectOp2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 2 s.flags,rip := s.rip+4}

theorem selectOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 454) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 2),4⟩] s (selectOp2 s) := by
  apply wrapperAt e.geometry (size os _) 454 ⟨.bin .cmp .q (.reg .rcx) (.imm 2),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp2
  all_goals try rfl

def selectOp3 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+501) else {s with rip := s.rip+6}

theorem selectOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 458) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 501,6⟩] s (selectOp3 s) := by
  apply wrapperAt e.geometry (size os _) 458 ⟨.jcc .e 501,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp3
  all_goals try rfl

def selectOp4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 12 s.flags,rip := s.rip+4}

theorem selectOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 464) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 12),4⟩] s (selectOp4 s) := by
  apply wrapperAt e.geometry (size os _) 464 ⟨.bin .cmp .q (.reg .rcx) (.imm 12),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp4
  all_goals try rfl

def selectOp5 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+590) else {s with rip := s.rip+6}

theorem selectOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 468) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 590,6⟩] s (selectOp5 s) := by
  apply wrapperAt e.geometry (size os _) 468 ⟨.jcc .e 590,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp5
  all_goals try rfl

def selectOp6 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 13 s.flags,rip := s.rip+4}

theorem selectOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 474) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 13),4⟩] s (selectOp6 s) := by
  apply wrapperAt e.geometry (size os _) 474 ⟨.bin .cmp .q (.reg .rcx) (.imm 13),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp6
  all_goals try rfl

def selectOp7 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+597) else {s with rip := s.rip+6}

theorem selectOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 478) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 597,6⟩] s (selectOp7 s) := by
  apply wrapperAt e.geometry (size os _) 478 ⟨.jcc .e 597,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp7
  all_goals try rfl

def selectOp8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 15 s.flags,rip := s.rip+4}

theorem selectOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 484) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 15),4⟩] s (selectOp8 s) := by
  apply wrapperAt e.geometry (size os _) 484 ⟨.bin .cmp .q (.reg .rcx) (.imm 15),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp8
  all_goals try rfl

def selectOp9 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+603) else {s with rip := s.rip+6}

theorem selectOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 488) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 603,6⟩] s (selectOp9 s) := by
  apply wrapperAt e.geometry (size os _) 488 ⟨.jcc .e 603,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp9
  all_goals try rfl

def selectOp10 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 16 s.flags,rip := s.rip+4}

theorem selectOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 494) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 16),4⟩] s (selectOp10 s) := by
  apply wrapperAt e.geometry (size os _) 494 ⟨.bin .cmp .q (.reg .rcx) (.imm 16),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp10
  all_goals try rfl

def selectOp11 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+663) else {s with rip := s.rip+6}

theorem selectOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 498) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 663,6⟩] s (selectOp11 s) := by
  apply wrapperAt e.geometry (size os _) 498 ⟨.jcc .e 663,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar selectOp11
  all_goals try rfl

end Quic.TPRead.X86_64
