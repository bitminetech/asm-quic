import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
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

def inst671 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+112)},rip := s.rip+5}

theorem at_inst671 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 671) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩] s (inst671 s) := by
  apply wrapperAt e.geometry (size os _) 671 ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst671
  all_goals try rfl

def inst676 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx},rip := s.rip+3}

theorem at_inst676 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 676) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (inst676 s) := by
  apply wrapperAt e.geometry (size os _) 676 ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst676
  all_goals try rfl

def inst679 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax-s.regs.r15)},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst679 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 679) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst679 s) := by
  apply wrapperAt e.geometry (size os _) 679 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst679
  all_goals try rfl

def inst682 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax,rip := s.rip+3}

theorem at_inst682 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 682) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩] s (inst682 s) := by
  apply wrapperAt e.geometry (size os _) 682 ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst682
  all_goals try rfl

def inst685 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsi+8) s.regs.r13,rip := s.rip+4}

theorem at_inst685 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 685) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r13), 4⟩] s (inst685 s) := by
  apply wrapperAt e.geometry (size os _) 685 ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r13), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst685
  all_goals try rfl

def inst689 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+24))},rip := s.rip+5}

theorem at_inst689 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 689) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst689 s) := by
  apply wrapperAt e.geometry (size os _) 689 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst689
  all_goals try rfl

def inst694 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsi+16) s.regs.rax,rip := s.rip+4}

theorem at_inst694 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 694) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩] s (inst694 s) := by
  apply wrapperAt e.geometry (size os _) 694 ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst694
  all_goals try rfl

def inst698 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.r14+88))},rip := s.rip+4}

theorem at_inst698 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 698) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 88}), 4⟩] s (inst698 s) := by
  apply wrapperAt e.geometry (size os _) 698 ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 88}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst698
  all_goals try rfl

def inst702 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsi+24) s.regs.rax,rip := s.rip+4}

theorem at_inst702 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 702) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩] s (inst702 s) := by
  apply wrapperAt e.geometry (size os _) 702 ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst702
  all_goals try rfl

def inst706 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst706 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 706) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst706 s) := by
  apply wrapperAt e.geometry (size os _) 706 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst706
  all_goals try rfl

def inst709 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.mem.readSize .q s.regs.rsp)},rip := s.rip+4}

theorem at_inst709 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 709) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩] s (inst709 s) := by
  apply wrapperAt e.geometry (size os _) 709 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst709
  all_goals try rfl

end Quic.FrameAck.X86_64
