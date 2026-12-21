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

def inst559 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+16)) 0 s.flags,rip := s.rip+6}

theorem at_inst559 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 559) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩] s (inst559 s) := by
  apply wrapperAt e.geometry (size os _) 559 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst559
  all_goals try rfl

def inst565 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+356) else {s with rip := s.rip+6}

theorem at_inst565 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 565) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 356, 6⟩] s (inst565 s) := by
  apply wrapperAt e.geometry (size os _) 565 ⟨.jcc .e 356, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst565
  all_goals try rfl

def inst571 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+16))},rip := s.rip+5}

theorem at_inst571 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 571) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst571 s) := by
  apply wrapperAt e.geometry (size os _) 571 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst571
  all_goals try rfl

def inst576 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (Value.trunc .d (Value.trunc .d s.regs.rax &&& 6))},flags := Flags.logic .d (Value.trunc .d s.regs.rax &&& 6) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 576) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) 576 ⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst576
  all_goals try rfl

def inst579 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .d (Value.trunc .d s.regs.rax) 6 s.flags,rip := s.rip+3}

theorem at_inst579 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 579) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .d (.reg .rax) (.imm 6), 3⟩] s (inst579 s) := by
  apply wrapperAt e.geometry (size os _) 579 ⟨.bin .cmp .d (.reg .rax) (.imm 6), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst579
  all_goals try rfl

def inst582 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+67) else {s with rip := s.rip+2}

theorem at_inst582 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 582) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 67, 2⟩] s (inst582 s) := by
  apply wrapperAt e.geometry (size os _) 582 ⟨.jcc .ne 67, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst582
  all_goals try rfl

def inst584 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.r15+208))},rip := s.rip+7}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 584) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 208}), 7⟩] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) 584 ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 208}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst584
  all_goals try rfl

def inst591 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (-1) s.flags,rip := s.rip+4}

theorem at_inst591 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 591) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩] s (inst591 s) := by
  apply wrapperAt e.geometry (size os _) 591 ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst591
  all_goals try rfl

def inst595 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+54) else {s with rip := s.rip+2}

theorem at_inst595 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 595) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 54, 2⟩] s (inst595 s) := by
  apply wrapperAt e.geometry (size os _) 595 ⟨.jcc .e 54, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst595
  all_goals try rfl

def inst597 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax-(s.mem.readSize .q (s.regs.rsp+32)))},flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+32)) s.flags,rip := s.rip+5}

theorem at_inst597 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 597) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst597 s) := by
  apply wrapperAt e.geometry (size os _) 597 ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst597
  all_goals try rfl

def inst602 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+47) else {s with rip := s.rip+2}

theorem at_inst602 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 602) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 47, 2⟩] s (inst602 s) := by
  apply wrapperAt e.geometry (size os _) 602 ⟨.jcc .b 47, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst602
  all_goals try rfl

def inst604 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rax,rip := s.rip+5}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 604) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) 604 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst604
  all_goals try rfl

def inst609 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst609 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 609) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst609 s) := by
  apply wrapperAt e.geometry (size os _) 609 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst609
  all_goals try rfl

def inst611 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 2 s.flags,rip := s.rip+4}

theorem at_inst611 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 611) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩] s (inst611 s) := by
  apply wrapperAt e.geometry (size os _) 611 ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst611
  all_goals try rfl

def inst615 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+4) else {s with rip := s.rip+2}

theorem at_inst615 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 615) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 4, 2⟩] s (inst615 s) := by
  apply wrapperAt e.geometry (size os _) 615 ⟨.jcc .ne 4, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst615
  all_goals try rfl

def inst617 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q s.regs.rsp)},rip := s.rip+4}

theorem at_inst617 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 617) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩] s (inst617 s) := by
  apply wrapperAt e.geometry (size os _) 617 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst617
  all_goals try rfl

def inst621 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax,rip := s.rip+5}

theorem at_inst621 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 621) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩] s (inst621 s) := by
  apply wrapperAt e.geometry (size os _) 621 ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst621
  all_goals try rfl

def inst626 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst626 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 626) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst626 s) := by
  apply wrapperAt e.geometry (size os _) 626 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst626
  all_goals try rfl

def inst629 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst629 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 629) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (inst629 s) := by
  apply wrapperAt e.geometry (size os _) 629 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst629
  all_goals try rfl

def inst634 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst634 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 634) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩] s (inst634 s) := by
  apply wrapperAt e.geometry (size os _) 634 ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst634
  all_goals try rfl

def inst639 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.regs.r15+208)},rip := s.rip+7}

theorem at_inst639 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 639) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .r15, disp := 208}, 7⟩] s (inst639 s) := by
  apply wrapperAt e.geometry (size os _) 639 ⟨.lea .q .rcx {base := some .r15, disp := 208}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst639
  all_goals try rfl

def inst651 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rsp+16)) &&& 1) s.undefBit.1 s.flags,rip := s.rip+9}

theorem at_inst651 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 651) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩] s (inst651 s) := by
  apply wrapperAt e.geometry (size os _) 651 ⟨.bin .test .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst651
  all_goals try rfl

end Quic.OnAck.X86_64
