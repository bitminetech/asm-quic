import Proofs.QuicFramesOutX86CryptoChoose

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

def inst725 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 6,rip := s.rip+5}

theorem at_inst725 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 725) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 6), 5⟩] s (inst725 s) := by
  apply wrapperAt e.geometry (size os _) 725 ⟨.mov .b (.mem {base := some .r12}) (.imm 6), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst725
  all_goals try rfl

def inst730 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst730 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 730) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst730 s) := by
  apply wrapperAt e.geometry (size os _) 730 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst730
  all_goals try rfl

def inst1209 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 1,rip := s.rip+5}

theorem at_inst1209 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1209) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 1), 5⟩] s (inst1209 s) := by
  apply wrapperAt e.geometry (size os _) 1209 ⟨.mov .b (.mem {base := some .r12}) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1209
  all_goals try rfl

def inst1214 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst1214 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1214) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst1214 s) := by
  apply wrapperAt e.geometry (size os _) 1214 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1214
  all_goals try rfl

def inst733 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) s.regs.rcx,rip := s.rip+5}

theorem at_inst733 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 733) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rcx), 5⟩] s (inst733 s) := by
  apply wrapperAt e.geometry (size os _) 733 ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst733
  all_goals try rfl

def inst738 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+120) s.regs.r8,rip := s.rip+5}

theorem at_inst738 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 738) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .r8), 5⟩] s (inst738 s) := by
  apply wrapperAt e.geometry (size os _) 738 ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst738
  all_goals try rfl

def inst743 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst743 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 743) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst743 s) := by
  apply wrapperAt e.geometry (size os _) 743 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst743
  all_goals try rfl

def inst746 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rcx},rip := s.rip+3}

theorem at_inst746 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 746) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rcx), 3⟩] s (inst746 s) := by
  apply wrapperAt e.geometry (size os _) 746 ⟨.mov .q (.reg .rsi) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst746
  all_goals try rfl

end Quic.FramesOut.X86_64
