import Proofs.QuicOnEEScratchCopy
import Proofs.QuicOnEEX86Parameters

namespace Quic.OnEE.X86_64

open X86
open Quic.Baseline Quic.OnEE.Registered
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

def inst415 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdx,rip := s.rip+5}

theorem at_inst415 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 415) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩] s (inst415 s) := by
  apply wrapperAt e.geometry (size os _) 415 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst415
  all_goals try rfl

def inst420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 420) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) 420 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst420
  all_goals try rfl

def inst423 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rax},rip := s.rip+3}

theorem at_inst423 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 423) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s (inst423 s) := by
  apply wrapperAt e.geometry (size os _) 423 ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst423
  all_goals try rfl

def inst426 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+8024},rip := s.rip+7}

theorem at_inst426 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 426) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩] s (inst426 s) := by
  apply wrapperAt e.geometry (size os _) 426 ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst426
  all_goals try rfl

end Quic.OnEE.X86_64
