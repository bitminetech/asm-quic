import Proofs.QuicStreamTellX86PublishCredit

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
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

def inst966 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15+16},rip := s.rip+4}

theorem at_inst966 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 966) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r15, disp := 16}, 4⟩] s (inst966 s) := by
  apply wrapperAt e.geometry (size os _) 966 ⟨.lea .q .rdi {base := some .r15, disp := 16}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst966
  all_goals try rfl

def inst970 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx},rip := s.rip+3}

theorem at_inst970 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 970) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩] s (inst970 s) := by
  apply wrapperAt e.geometry (size os _) 970 ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst970
  all_goals try rfl

def inst973 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbp},rip := s.rip+3}

theorem at_inst973 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 973) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩] s (inst973 s) := by
  apply wrapperAt e.geometry (size os _) 973 ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst973
  all_goals try rfl

end Quic.StreamTell.X86_64
