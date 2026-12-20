import Proofs.QuicFramesOutX86Active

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

def inst467 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 2},rip := s.rip+5}

theorem at_inst467 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 467) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩] s (inst467 s) := by
  apply wrapperAt e.geometry (size os _) 467 ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst467
  all_goals try rfl

def inst472 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+128) s.regs.rsi,rip := s.rip+8}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 472) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rsi), 8⟩] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) 472 ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rsi), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst472
  all_goals try rfl

def inst480 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+128},rip := s.rip+8}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 480) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) 480 ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst480
  all_goals try rfl

def inst488 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+136},rip := s.rip+8}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 488) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 136}, 8⟩] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) 488 ⟨.lea .q .rsi {base := some .rsp, disp := 136}, 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst488
  all_goals try rfl

def inst532 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 1},rip := s.rip+5}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 532) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) 532 ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst532
  all_goals try rfl

def inst537 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+128) s.regs.rsi,rip := s.rip+8}

theorem at_inst537 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 537) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rsi), 8⟩] s (inst537 s) := by
  apply wrapperAt e.geometry (size os _) 537 ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rsi), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst537
  all_goals try rfl

def inst545 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+128},rip := s.rip+8}

theorem at_inst545 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 545) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩] s (inst545 s) := by
  apply wrapperAt e.geometry (size os _) 545 ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst545
  all_goals try rfl

def inst553 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+136},rip := s.rip+8}

theorem at_inst553 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 553) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 136}, 8⟩] s (inst553 s) := by
  apply wrapperAt e.geometry (size os _) 553 ⟨.lea .q .rsi {base := some .rsp, disp := 136}, 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst553
  all_goals try rfl

end Quic.FramesOut.X86_64
