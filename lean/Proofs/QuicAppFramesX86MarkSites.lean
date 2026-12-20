import Proofs.QuicAppFramesX86Admission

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

def inst173 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst173 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 173) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst173 s) := by
  apply wrapperAt e.geometry (size os _) 173 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst173
  all_goals try rfl

def inst279 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst279 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 279) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst279 s) := by
  apply wrapperAt e.geometry (size os _) 279 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst279
  all_goals try rfl

def inst476 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 476) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) 476 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst476
  all_goals try rfl

def inst661 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst661 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 661) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst661 s) := by
  apply wrapperAt e.geometry (size os _) 661 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst661
  all_goals try rfl

def inst846 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst846 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 846) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩] s (inst846 s) := by
  apply wrapperAt e.geometry (size os _) 846 ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst846
  all_goals try rfl


end Quic.AppFrames.X86_64
