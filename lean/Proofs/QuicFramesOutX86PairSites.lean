import Proofs.QuicFramesOutX86ThroughLength

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst845 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.writeView .b s.regs.rcx (s.mem.readSize .b (s.regs.rsp+40))},rip := s.rip+4}

theorem at_inst845 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 845) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 4⟩] s (inst845 s) := by
  apply wrapperAt e.geometry (size os _) 845 ⟨.mov .b (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst845
  all_goals try rfl

def inst849 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 (Value.trunc .b s.regs.rcx),rip := s.rip+4}

theorem at_inst849 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 849) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.reg .rcx), 4⟩] s (inst849 s) := by
  apply wrapperAt e.geometry (size os _) 849 ⟨.mov .b (.mem {base := some .r12}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst849
  all_goals try rfl

def inst853 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.writeView .b s.regs.rcx (s.mem.readSize .b (s.regs.rsp+41))},rip := s.rip+4}

theorem at_inst853 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 853) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rcx) (.mem {base := some .rsp, disp := 41}), 4⟩] s (inst853 s) := by
  apply wrapperAt e.geometry (size os _) 853 ⟨.mov .b (.reg .rcx) (.mem {base := some .rsp, disp := 41}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst853
  all_goals try rfl

def inst857 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.r12+1) (Value.trunc .b s.regs.rcx),rip := s.rip+5}

theorem at_inst857 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 857) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12, disp := 1}) (.reg .rcx), 5⟩] s (inst857 s) := by
  apply wrapperAt e.geometry (size os _) 857 ⟨.mov .b (.mem {base := some .r12, disp := 1}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst857
  all_goals try rfl

def inst862 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12+2},rip := s.rip+5}

theorem at_inst862 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 862) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r12, disp := 2}, 5⟩] s (inst862 s) := by
  apply wrapperAt e.geometry (size os _) 862 ⟨.lea .q .rdi {base := some .r12, disp := 2}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst862
  all_goals try rfl

end Quic.FramesOut.X86_64
