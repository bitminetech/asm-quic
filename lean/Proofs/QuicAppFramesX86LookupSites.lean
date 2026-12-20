import Proofs.QuicAppFramesX86Controls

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

def inst855 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2184)},rip := s.rip+7}

theorem at_inst855 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 855) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩] s (inst855 s) := by
  apply wrapperAt e.geometry (size os _) 855 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst855
  all_goals try rfl

def inst862 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax,rip := s.rip+5}

theorem at_inst862 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 862) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩] s (inst862 s) := by
  apply wrapperAt e.geometry (size os _) 862 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst862
  all_goals try rfl

def inst867 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst867 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 867) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩] s (inst867 s) := by
  apply wrapperAt e.geometry (size os _) 867 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst867
  all_goals try rfl

def inst872 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi 18446744073709551615 s.flags,rip := s.rip+4}

theorem at_inst872 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 872) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.imm (-1)), 4⟩] s (inst872 s) := by
  apply wrapperAt e.geometry (size os _) 872 ⟨.bin .cmp .q (.reg .rdi) (.imm (-1)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst872
  all_goals try rfl

def inst876 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+141) else {s with rip := s.rip+6}

theorem at_inst876 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 876) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 141, 6⟩] s (inst876 s) := by
  apply wrapperAt e.geometry (size os _) 876 ⟨.jcc .e 141, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst876
  all_goals try rfl

end Quic.AppFrames.X86_64
