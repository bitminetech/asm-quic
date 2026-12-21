import Proofs.QuicOnAckX86Prologue

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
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

def inst660 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+246) else {s with rip := s.rip+6}

theorem at_inst660 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 660) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 246, 6⟩] s (inst660 s) := by
  apply wrapperAt e.geometry (size os _) 660 ⟨.jcc .e 246, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst660
  all_goals try rfl

def inst666 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx},rip := s.rip+3}

theorem at_inst666 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 666) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (inst666 s) := by
  apply wrapperAt e.geometry (size os _) 666 ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst666
  all_goals try rfl

def inst669 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax-s.regs.r15)},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst669 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 669) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst669 s) := by
  apply wrapperAt e.geometry (size os _) 669 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst669
  all_goals try rfl

def inst672 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax,rip := s.rip+5}

theorem at_inst672 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 672) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩] s (inst672 s) := by
  apply wrapperAt e.geometry (size os _) 672 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst672
  all_goals try rfl

def inst677 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rbp,rip := s.rip+5}

theorem at_inst677 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 677) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩] s (inst677 s) := by
  apply wrapperAt e.geometry (size os _) 677 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst677
  all_goals try rfl

def inst682 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst682 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 682) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst682 s) := by
  apply wrapperAt e.geometry (size os _) 682 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst682
  all_goals try rfl

def inst685 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+40)},rip := s.rip+5}

theorem at_inst685 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 685) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (inst685 s) := by
  apply wrapperAt e.geometry (size os _) 685 ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst685
  all_goals try rfl

def inst695 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) 0,rip := s.rip+9}

theorem at_inst695 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 695) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩] s (inst695 s) := by
  apply wrapperAt e.geometry (size os _) 695 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst695
  all_goals try rfl

def inst704 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.mem.readSize .q (s.regs.rsp+8))},rip := s.rip+5}

theorem at_inst704 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 704) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst704 s) := by
  apply wrapperAt e.geometry (size os _) 704 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst704
  all_goals try rfl

def inst709 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi (s.mem.readSize .q (s.regs.rbx+2216)) s.flags,rip := s.rip+7}

theorem at_inst709 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 709) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rbx, disp := 2216}), 7⟩] s (inst709 s) := by
  apply wrapperAt e.geometry (size os _) 709 ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rbx, disp := 2216}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst709
  all_goals try rfl

def inst716 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+103) else {s with rip := s.rip+2}

theorem at_inst716 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 716) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 103, 2⟩] s (inst716 s) := by
  apply wrapperAt e.geometry (size os _) 716 ⟨.jcc .ae 103, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst716
  all_goals try rfl

def inst718 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rdi,rip := s.rip+5}

theorem at_inst718 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 718) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩] s (inst718 s) := by
  apply wrapperAt e.geometry (size os _) 718 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst718
  all_goals try rfl

def inst723 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst723 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 723) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst723 s) := by
  apply wrapperAt e.geometry (size os _) 723 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst723
  all_goals try rfl

def inst726 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst726 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 726) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩] s (inst726 s) := by
  apply wrapperAt e.geometry (size os _) 726 ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst726
  all_goals try rfl

def inst731 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+88)},rip := s.rip+5}

theorem at_inst731 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 731) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩] s (inst731 s) := by
  apply wrapperAt e.geometry (size os _) 731 ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst731
  all_goals try rfl

end Quic.OnAck.X86_64
