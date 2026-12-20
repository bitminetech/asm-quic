import Proofs.QuicOnClientHelloInnerField
import Proofs.QuicOnClientHelloX86Parameters

namespace Quic.OnClientHello.X86_64.Inner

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

def guardOffset : InnerField → Nat
  | .version => 1256
  | .groups => 1387
  | .group => 1526
  | .shares => 1665
  | .shareGroup => 1804
  | .shareLength => 1919

def backwardsDisp : InnerField → Int
  | .version => 1196
  | .groups => 1065
  | .group => 926
  | .shares => 787
  | .shareGroup => 648
  | .shareLength => 533

def shortDisp : InnerField → Int
  | .version => 1186
  | .groups => 1055
  | .group => 916
  | .shares => 777
  | .shareGroup => 638
  | .shareLength => 523

def boundStep0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsi},rip := s.rip+3}

theorem at_boundStep0 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 0)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩] s (boundStep0 s) := by
  apply wrapperAt e.geometry (size os _) (guardOffset k + 0) ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar boundStep0
  all_goals try rfl

def boundStep3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rdi},flags := Flags.sub .q s.regs.rcx s.regs.rdi s.flags,rip := s.rip+3}

theorem at_boundStep3 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 3)) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩] s (boundStep3 s) := by
  apply wrapperAt e.geometry (size os _) (guardOffset k + 3) ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar boundStep3
  all_goals try rfl

def boundStep6 (k : InnerField) (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+(BitVec.ofInt 64 (backwardsDisp k))) else {s with rip := s.rip+6}

theorem at_boundStep6 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 6)) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (backwardsDisp k), 6⟩] s (boundStep6 k s) := by
  apply wrapperAt e.geometry (size os _) (guardOffset k + 6) ⟨.jcc .b (backwardsDisp k), 6⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar boundStep6
  all_goals try rfl

def boundStep12 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 2 s.flags,rip := s.rip+4}

theorem at_boundStep12 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 12)) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩] s (boundStep12 s) := by
  apply wrapperAt e.geometry (size os _) (guardOffset k + 12) ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar boundStep12
  all_goals try rfl

def boundStep16 (k : InnerField) (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+(BitVec.ofInt 64 (shortDisp k))) else {s with rip := s.rip+6}

theorem at_boundStep16 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (guardOffset k + 16)) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (shortDisp k), 6⟩] s (boundStep16 k s) := by
  apply wrapperAt e.geometry (size os _) (guardOffset k + 16) ⟨.jcc .b (shortDisp k), 6⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar boundStep16
  all_goals try rfl

end Quic.OnClientHello.X86_64.Inner
