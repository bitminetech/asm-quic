import Proofs.QuicStreamOutX86ThroughRecord

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def inst395 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst395 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 395) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst395 s) := by
  apply wrapperAt e.geometry (size os _) 395 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst395
  all_goals try rfl

def inst631 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst631 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 631) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst631 s) := by
  apply wrapperAt e.geometry (size os _) 631 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst631
  all_goals try rfl

def inst876 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst876 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 876) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst876 s) := by
  apply wrapperAt e.geometry (size os _) 876 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst876
  all_goals try rfl

end Quic.StreamOut.X86_64
