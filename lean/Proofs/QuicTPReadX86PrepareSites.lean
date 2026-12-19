import Proofs.QuicTPReadX86CopyCID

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

def prepOp0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32},rip := s.rip+5}

theorem prepOpStep0 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (prepareSite k + 0)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32},5⟩] s (prepOp0 s) := by
  apply wrapperAt e.geometry (size os _) (prepareSite k + 0) ⟨.lea .q .rdi {base := some .rsp, disp := 32},5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prepOp0
  all_goals try rfl

def prepOp1 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+3}

theorem prepOpStep1 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (prepareSite k + 5)) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩] s (prepOp1 s) := by
  apply wrapperAt e.geometry (size os _) (prepareSite k + 5) ⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prepOp1
  all_goals try rfl

def prepOp2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r8 s.undefBit.1 s.flags, rip := s.rip+3}

theorem prepOpStep2 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (prepareSite k + 8)) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩] s (prepOp2 s) := by
  apply wrapperAt e.geometry (size os _) (prepareSite k + 8) ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prepOp2
  all_goals try rfl

def prepOp3 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+16) else {s with rip := s.rip+2}

theorem prepOpStep3 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (prepareSite k + 11)) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 16,2⟩] s (prepOp3 s) := by
  apply wrapperAt e.geometry (size os _) (prepareSite k + 11) ⟨.jcc .e 16,2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prepOp3
  all_goals try rfl

end Quic.TPRead.X86_64
