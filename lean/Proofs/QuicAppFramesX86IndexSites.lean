import Proofs.QuicAppFramesX86IndexRun

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst882 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rdi,rip := s.rip+5}

theorem at_inst882 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 882) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩] s (inst882 s) := by
  apply wrapperAt e.geometry (size os _) 882 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst882
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst887 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15+928},rip := s.rip+7}

theorem at_inst887 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 887) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩] s (inst887 s) := by
  apply wrapperAt e.geometry (size os _) 887 ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst887
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst894 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst894 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 894) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩] s (inst894 s) := by
  apply wrapperAt e.geometry (size os _) 894 ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst894
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst899 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+88},rip := s.rip+5}

theorem at_inst899 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 899) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩] s (inst899 s) := by
  apply wrapperAt e.geometry (size os _) 899 ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst899
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.X86_64
