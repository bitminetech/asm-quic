import Proofs.QuicFramesOutX86AfterPut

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

def inst355 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12+1},rip := s.rip+5}

theorem at_inst355 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 355) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r12, disp := 1}, 5⟩] s (inst355 s) := by
  apply wrapperAt e.geometry (size os _) 355 ⟨.lea .q .rdi {base := some .r12, disp := 1}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst355
  all_goals try rfl

def inst360 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbx+80)},rip := s.rip+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 360) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 80}), 4⟩] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) 360 ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 80}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst360
  all_goals try rfl

def inst364 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rsi,rip := s.rip+5}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 364) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) 364 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst364
  all_goals try rfl

def inst369 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) 8,rip := s.rip+9}

theorem at_inst369 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 369) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 8), 9⟩] s (inst369 s) := by
  apply wrapperAt e.geometry (size os _) 369 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 8), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst369
  all_goals try rfl

def inst378 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rdi,rip := s.rip+5}

theorem at_inst378 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 378) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rdi), 5⟩] s (inst378 s) := by
  apply wrapperAt e.geometry (size os _) 378 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst378
  all_goals try rfl

def inst383 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst383 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 383) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩] s (inst383 s) := by
  apply wrapperAt e.geometry (size os _) 383 ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst383
  all_goals try rfl

def inst388 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+72},rip := s.rip+5}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 388) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) 388 ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst388
  all_goals try rfl

def inst393 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst393 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 393) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst393 s) := by
  apply wrapperAt e.geometry (size os _) 393 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst393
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

def inst749 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rsi,rip := s.rip+5}

theorem at_inst749 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 749) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩] s (inst749 s) := by
  apply wrapperAt e.geometry (size os _) 749 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst749
  all_goals try rfl

def inst754 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) 8,rip := s.rip+9}

theorem at_inst754 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 754) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 8), 9⟩] s (inst754 s) := by
  apply wrapperAt e.geometry (size os _) 754 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 8), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst754
  all_goals try rfl

def inst763 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rdi,rip := s.rip+5}

theorem at_inst763 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 763) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rdi), 5⟩] s (inst763 s) := by
  apply wrapperAt e.geometry (size os _) 763 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst763
  all_goals try rfl

def inst768 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 768) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) 768 ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst768
  all_goals try rfl

def inst773 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+72},rip := s.rip+5}

theorem at_inst773 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 773) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (inst773 s) := by
  apply wrapperAt e.geometry (size os _) 773 ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst773
  all_goals try rfl

def inst778 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst778 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 778) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst778 s) := by
  apply wrapperAt e.geometry (size os _) 778 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst778
  all_goals try rfl

end Quic.FramesOut.X86_64
