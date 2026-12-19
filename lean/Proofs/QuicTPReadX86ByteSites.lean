import Proofs.QuicTPReadX86Guard
import Proofs.QuicTPReadSiteKind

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


def byteOffset : ReadKind → Nat
  | .tag => 164
  | .size => 296
  | .integer => 553

def byte0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rdi+s.regs.r9))},rip := s.rip+4}

theorem bytePath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 0)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩] s (byte0 s) := by
  apply wrapperAt e.geometry (size os _) (byteOffset k + 0) ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar byte0
  all_goals try rfl

def byte1 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r9+32) (Value.trunc .b s.regs.rax),rip := s.rip+5}

theorem bytePath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 4)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩] s (byte1 s) := by
  apply wrapperAt e.geometry (size os _) (byteOffset k + 4) ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar byte1
  all_goals try rfl

def byte2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r9+1},flags := Flags.inc .q s.regs.r9 s.flags,rip := s.rip+3}

theorem bytePath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 9)) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r9), 3⟩] s (byte2 s) := by
  apply wrapperAt e.geometry (size os _) (byteOffset k + 9) ⟨.un .inc .q (.reg .r9), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar byte2
  all_goals try rfl

def byte3 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags,rip := s.rip+3}

theorem bytePath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 12)) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩] s (byte3 s) := by
  apply wrapperAt e.geometry (size os _) (byteOffset k + 12) ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar byte3
  all_goals try rfl

def byte4 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-17)) else {s with rip := s.rip+2}

theorem bytePath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 15)) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-17), 2⟩] s (byte4 s) := by
  apply wrapperAt e.geometry (size os _) (byteOffset k + 15) ⟨.jcc .b (-17), 2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar byte4
  all_goals try rfl

end Quic.TPRead.X86_64
