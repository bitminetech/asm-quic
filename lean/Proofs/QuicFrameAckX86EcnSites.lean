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

def inst610 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r14+96)) 3 s.flags,rip := s.rip+5}

theorem at_inst610 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 610) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .r14, disp := 96}) (.imm 3), 5⟩] s (inst610 s) := by
  apply wrapperAt e.geometry (size os _) 610 ⟨.bin .cmp .q (.mem {base := some .r14, disp := 96}) (.imm 3), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst610
  all_goals try rfl

def inst615 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+54) else {s with rip := s.rip+2}

theorem at_inst615 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 615) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 54, 2⟩] s (inst615 s) := by
  apply wrapperAt e.geometry (size os _) 615 ⟨.jcc .ne 54, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst615
  all_goals try rfl

def inst617 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.mem.readSize .q (s.regs.rsp+152))},rip := s.rip+8}

theorem at_inst617 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 617) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 152}), 8⟩] s (inst617 s) := by
  apply wrapperAt e.geometry (size os _) 617 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 152}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst617
  all_goals try rfl

def inst625 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst625 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 625) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst625 s) := by
  apply wrapperAt e.geometry (size os _) 625 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst625
  all_goals try rfl

def inst630 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := (s.regs.rbp-s.regs.rdi)},flags := Flags.sub .q s.regs.rbp s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst630 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 630) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rbp) (.reg .rdi), 3⟩] s (inst630 s) := by
  apply wrapperAt e.geometry (size os _) 630 ⟨.bin .sub .q (.reg .rbp) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst630
  all_goals try rfl

def inst633 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rbp,rip := s.rip+3}

theorem at_inst633 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 633) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsi}) (.reg .rbp), 3⟩] s (inst633 s) := by
  apply wrapperAt e.geometry (size os _) 633 ⟨.mov .q (.mem {base := some .rsi}) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst633
  all_goals try rfl

def inst636 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := (s.regs.r12-s.regs.rdi)},flags := Flags.sub .q s.regs.r12 s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst636 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 636) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r12) (.reg .rdi), 3⟩] s (inst636 s) := by
  apply wrapperAt e.geometry (size os _) 636 ⟨.bin .sub .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst636
  all_goals try rfl

def inst639 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsi+8) s.regs.r12,rip := s.rip+4}

theorem at_inst639 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 639) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r12), 4⟩] s (inst639 s) := by
  apply wrapperAt e.geometry (size os _) 639 ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r12), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst639
  all_goals try rfl

def inst643 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst643 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 643) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (inst643 s) := by
  apply wrapperAt e.geometry (size os _) 643 ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst643
  all_goals try rfl

def inst653 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst653 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 653) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst653 s) := by
  apply wrapperAt e.geometry (size os _) 653 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst653
  all_goals try rfl

def inst656 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+89) else {s with rip := s.rip+2}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 656) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 89, 2⟩] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) 656 ⟨.jcc .ne 89, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst656
  all_goals try rfl

def inst658 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := (s.mem.readSize .q (s.regs.rsp+152))},rip := s.rip+8}

theorem at_inst658 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 658) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 152}), 8⟩] s (inst658 s) := by
  apply wrapperAt e.geometry (size os _) 658 ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 152}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst658
  all_goals try rfl

def inst666 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := (s.regs.rbp+(s.mem.readSize .q (s.regs.rsp+72)))},flags := Flags.add .q s.regs.rbp (s.mem.readSize .q (s.regs.rsp+72)) s.flags,rip := s.rip+5}

theorem at_inst666 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 666) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbp) (.mem {base := some .rsp, disp := 72}), 5⟩] s (inst666 s) := by
  apply wrapperAt e.geometry (size os _) 666 ⟨.bin .add .q (.reg .rbp) (.mem {base := some .rsp, disp := 72}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst666
  all_goals try rfl

end Quic.FrameAck.X86_64
