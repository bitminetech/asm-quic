import Proofs.QuicV3X86_64Width
import Proofs.QuicTPReadX86Extensions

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

def duplicateOp0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1},rip := s.rip+5}

theorem duplicateOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 423) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 1),5⟩] s (duplicateOp0 s) := by
  apply wrapperAt e.geometry (size os _) 423 ⟨.mov .d (.reg .rax) (.imm 1),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar duplicateOp0
  all_goals try rfl

def duplicateOp1 (s : Cpu) : Cpu :=
  Quic.V3.X86_64.shifted s .shl .q .rax (Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)) 3

theorem duplicateOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 428) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .rax) .cl,3⟩] s (duplicateOp1 s) := by
  apply wrapperAt e.geometry (size os _) 428 ⟨.shift .shl .q (.reg .rax) .cl,3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  exact Quic.V3.X86_64.shiftStep s live .shl .q .rax .cl 3

def duplicateOp2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q s.regs.rsp &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+4}

theorem duplicateOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 431) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rsp}) (.reg .rax),4⟩] s (duplicateOp2 s) := by
  apply wrapperAt e.geometry (size os _) 431 ⟨.bin .test .q (.mem {base := some .rsp}) (.reg .rax),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar duplicateOp2
  all_goals try rfl

def duplicateOp3 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+1000) else {s with rip := s.rip+6}

theorem duplicateOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 435) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 1000,6⟩] s (duplicateOp3 s) := by
  apply wrapperAt e.geometry (size os _) 435 ⟨.jcc .ne 1000,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar duplicateOp3
  all_goals try rfl

def duplicateOp4 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| s.regs.rax
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+4}

theorem duplicateOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 441) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.reg .rax),4⟩] s (duplicateOp4 s) := by
  apply wrapperAt e.geometry (size os _) 441 ⟨.bin .or .q (.mem {base := some .rsp}) (.reg .rax),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar duplicateOp4
  all_goals try rfl

end Quic.TPRead.X86_64
