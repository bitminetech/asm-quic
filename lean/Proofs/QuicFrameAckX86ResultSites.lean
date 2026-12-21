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

def inst718 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst718 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 718) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (inst718 s) := by
  apply wrapperAt e.geometry (size os _) 718 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst718
  all_goals try rfl

def inst720 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+12)

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 720) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 12), 2⟩] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) 720 ⟨.jmp (.rel 12), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst720
  all_goals try rfl

def inst722 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 7},rip := s.rip+5}

theorem at_inst722 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 722) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩] s (inst722 s) := by
  apply wrapperAt e.geometry (size os _) 722 ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst722
  all_goals try rfl

def inst727 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+5)

theorem at_inst727 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 727) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 5), 2⟩] s (inst727 s) := by
  apply wrapperAt e.geometry (size os _) 727 ⟨.jmp (.rel 5), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst727
  all_goals try rfl

def inst729 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 10},rip := s.rip+5}

theorem at_inst729 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 729) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdx) (.imm 10), 5⟩] s (inst729 s) := by
  apply wrapperAt e.geometry (size os _) 729 ⟨.mov .d (.reg .rdx) (.imm 10), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst729
  all_goals try rfl

def inst734 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbp},rip := s.rip+3}

theorem at_inst734 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 734) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩] s (inst734 s) := by
  apply wrapperAt e.geometry (size os _) 734 ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst734
  all_goals try rfl

def inst737 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax-(s.mem.readSize .q (s.regs.rsp+152)))},flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+152)) s.flags,rip := s.rip+8}

theorem at_inst737 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 737) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 152}), 8⟩] s (inst737 s) := by
  apply wrapperAt e.geometry (size os _) 737 ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 152}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst737
  all_goals try rfl

def inst745 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+7)

theorem at_inst745 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 745) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 7), 2⟩] s (inst745 s) := by
  apply wrapperAt e.geometry (size os _) 745 ⟨.jmp (.rel 7), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst745
  all_goals try rfl

def inst747 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst747 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 747) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst747 s) := by
  apply wrapperAt e.geometry (size os _) 747 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst747
  all_goals try rfl

def inst749 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 7},rip := s.rip+5}

theorem at_inst749 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 749) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩] s (inst749 s) := by
  apply wrapperAt e.geometry (size os _) 749 ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst749
  all_goals try rfl

def inst754 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rsp+144))},rip := s.rip+8}

theorem at_inst754 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 754) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 144}), 8⟩] s (inst754 s) := by
  apply wrapperAt e.geometry (size os _) 754 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 144}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst754
  all_goals try rfl

def inst762 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax,rip := s.rip+3}

theorem at_inst762 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 762) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩] s (inst762 s) := by
  apply wrapperAt e.geometry (size os _) 762 ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst762
  all_goals try rfl

def inst765 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+8) s.regs.rdx,rip := s.rip+4}

theorem at_inst765 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 765) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .rdx), 4⟩] s (inst765 s) := by
  apply wrapperAt e.geometry (size os _) 765 ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .rdx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst765
  all_goals try rfl

def inst769 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst769 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 769) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst769 s) := by
  apply wrapperAt e.geometry (size os _) 769 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst769
  all_goals try rfl

end Quic.FrameAck.X86_64
