import Proofs.QuicTPReadX86CIDInvoke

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

def argOp0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem argOpStep0 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 0)) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩] s (argOp0 s) := by
  apply wrapperAt e.geometry (size os _) (passSite k + 0) ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar argOp0
  all_goals try rfl

def argOp1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+16},rip := s.rip+5}

theorem argOpStep1 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 2)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 16},5⟩] s (argOp1 s) := by
  apply wrapperAt e.geometry (size os _) (passSite k + 2) ⟨.lea .q .rsi {base := some .rsp, disp := 16},5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar argOp1
  all_goals try rfl

def argOp2 (k : Identity) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbx+BitVec.ofNat 64 k.offset},rip := s.rip+7}

theorem argOpStep2 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 7)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rbx, disp := BitVec.ofNat 64 k.offset},7⟩] s (argOp2 k s) := by
  apply wrapperAt e.geometry (size os _) (passSite k + 7) ⟨.lea .q .rdx {base := some .rbx, disp := BitVec.ofNat 64 k.offset},7⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar argOp2
  all_goals try rfl

def argOp3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+80},rip := s.rip+5}

theorem argOpStep3 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 14)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 80},5⟩] s (argOp3 s) := by
  apply wrapperAt e.geometry (size os _) (passSite k + 14) ⟨.lea .q .rcx {base := some .rsp, disp := 80},5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar argOp3
  all_goals try rfl

end Quic.TPRead.X86_64
