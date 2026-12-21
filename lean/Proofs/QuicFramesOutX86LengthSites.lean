import Proofs.QuicFramesOutX86LengthRun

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

def inst817 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem at_inst817 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 817) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (inst817 s) := by
  apply wrapperAt e.geometry (size os _) 817 ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst817
  all_goals try rfl

def inst820 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+120)},rip := s.rip+5}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 820) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 120}), 5⟩] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) 820 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 120}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst820
  all_goals try rfl

def inst825 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rsi,rip := s.rip+5}

theorem at_inst825 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 825) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (inst825 s) := by
  apply wrapperAt e.geometry (size os _) 825 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst825
  all_goals try rfl

def inst830 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst830 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 830) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (inst830 s) := by
  apply wrapperAt e.geometry (size os _) 830 ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst830
  all_goals try rfl

def inst835 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst835 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 835) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (inst835 s) := by
  apply wrapperAt e.geometry (size os _) 835 ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst835
  all_goals try rfl

end Quic.FramesOut.X86_64
