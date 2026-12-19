import Proofs.QuicTPReadX86GuardField
import Proofs.QuicTPReadStagedID

namespace Quic.TPRead.X86_64

open X86
open Quic.Baseline Quic.TPRead.Registered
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


def cidByteOffset : Identity → Nat
  | .original => 920
  | .initial => 1125
  | .retry => 1220

def cidByte0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.r12+s.regs.r9))},rip := s.rip+4}

theorem cidBytePath0 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 0)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .r12, index := some .r9}), 4⟩] s (cidByte0 s) := by
  apply wrapperAt e.geometry (size os _) (cidByteOffset k + 0) ⟨.mov .b (.reg .rax) (.mem {base := some .r12, index := some .r9}), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar cidByte0
  all_goals try rfl

def cidByte1 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rdi+s.regs.r9) (Value.trunc .b s.regs.rax),rip := s.rip+4}

theorem cidBytePath1 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 4)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rdi, index := some .r9}) (.reg .rax), 4⟩] s (cidByte1 s) := by
  apply wrapperAt e.geometry (size os _) (cidByteOffset k + 4) ⟨.mov .b (.mem {base := some .rdi, index := some .r9}) (.reg .rax), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar cidByte1
  all_goals try rfl

def cidByte2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r9+1},flags := Flags.inc .q s.regs.r9 s.flags,rip := s.rip+3}

theorem cidBytePath2 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 8)) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r9), 3⟩] s (cidByte2 s) := by
  apply wrapperAt e.geometry (size os _) (cidByteOffset k + 8) ⟨.un .inc .q (.reg .r9), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar cidByte2
  all_goals try rfl

def cidByte3 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags,rip := s.rip+3}

theorem cidBytePath3 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 11)) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩] s (cidByte3 s) := by
  apply wrapperAt e.geometry (size os _) (cidByteOffset k + 11) ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar cidByte3
  all_goals try rfl

def cidByte4 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-16)) else {s with rip := s.rip+2}

theorem cidBytePath4 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 14)) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-16), 2⟩] s (cidByte4 s) := by
  apply wrapperAt e.geometry (size os _) (cidByteOffset k + 14) ⟨.jcc .b (-16), 2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar cidByte4
  all_goals try rfl

end Quic.TPRead.X86_64
