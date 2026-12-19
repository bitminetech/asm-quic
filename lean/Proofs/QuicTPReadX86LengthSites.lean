import Proofs.QuicTPReadX86Header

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

def lengthOp0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem lengthOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 367) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩] s (lengthOp0 s) := by
  apply wrapperAt e.geometry (size os _) 367 ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar lengthOp0
  all_goals try rfl

def lengthOp1 (s : Cpu) : Cpu :=
  {s with rip := s.rip+6}

theorem lengthOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 370) (skip : Cc.e.eval s.flags = false) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 1065,6⟩] s (lengthOp1 s) := by
  apply wrapperAt e.geometry (size os _) 370 ⟨.jcc .e 1065,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar lengthOp1
  all_goals try rfl

def lengthOp2 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rdx,rip := s.rip+5}

theorem lengthOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 376) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx),5⟩] s (lengthOp2 s) := by
  apply wrapperAt e.geometry (size os _) 376 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar lengthOp2
  all_goals try rfl

def lengthOp3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13},rip := s.rip+3}

theorem lengthOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 381) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r13),3⟩] s (lengthOp3 s) := by
  apply wrapperAt e.geometry (size os _) 381 ⟨.mov .q (.reg .rcx) (.reg .r13),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar lengthOp3
  all_goals try rfl

def lengthOp4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem lengthOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 384) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax),3⟩] s (lengthOp4 s) := by
  apply wrapperAt e.geometry (size os _) 384 ⟨.bin .sub .q (.reg .rcx) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar lengthOp4
  all_goals try rfl

def lengthOp5 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags,rip := s.rip+3}

theorem lengthOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 387) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx),3⟩] s (lengthOp5 s) := by
  apply wrapperAt e.geometry (size os _) 387 ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar lengthOp5
  all_goals try rfl

def lengthOp6 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+1045) else {s with rip := s.rip+6}

theorem lengthOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 390) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 1045,6⟩] s (lengthOp6 s) := by
  apply wrapperAt e.geometry (size os _) 390 ⟨.jcc .a 1045,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar lengthOp6
  all_goals try rfl

end Quic.TPRead.X86_64
