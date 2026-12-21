import Proofs.QuicConnTellX86Epilogue

namespace Quic.ConnTell.X86_64

open X86
open Quic.Baseline Quic.ConnTell.Registered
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

def inst476 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 4},rip := s.rip+5}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 476) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 4), 5⟩] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) 476 ⟨.mov .d (.reg .rdi) (.imm 4), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst476
  all_goals try rfl

def inst481 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 48},rip := s.rip+5}

theorem at_inst481 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 481) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 48), 5⟩] s (inst481 s) := by
  apply wrapperAt e.geometry (size os _) 481 ⟨.mov .d (.reg .rsi) (.imm 48), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst481
  all_goals try rfl

def inst486 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst486 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 486) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst486 s) := by
  apply wrapperAt e.geometry (size os _) 486 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst486
  all_goals try rfl

def inst491 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst491 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 491) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst491 s) := by
  apply wrapperAt e.geometry (size os _) 491 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst491
  all_goals try rfl

def inst496 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 496) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) 496 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst496
  all_goals try rfl

def inst499 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst499 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 499) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst499 s) := by
  apply wrapperAt e.geometry (size os _) 499 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst499
  all_goals try rfl

def inst504 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 504) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) 504 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst504
  all_goals try rfl

def inst514 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst514 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 514) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst514 s) := by
  apply wrapperAt e.geometry (size os _) 514 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst514
  all_goals try rfl

def inst517 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+146) else {s with rip := s.rip+6}

theorem at_inst517 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 517) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 146, 6⟩] s (inst517 s) := by
  apply wrapperAt e.geometry (size os _) 517 ⟨.jcc .ne 146, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst517
  all_goals try rfl

def inst523 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+80))},rip := s.rip+5}

theorem at_inst523 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 523) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst523 s) := by
  apply wrapperAt e.geometry (size os _) 523 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst523
  all_goals try rfl

def inst528 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r14)},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 528) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) 528 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst528
  all_goals try rfl

def inst531 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rax},rip := s.rip+3}

theorem at_inst531 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 531) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩] s (inst531 s) := by
  apply wrapperAt e.geometry (size os _) 531 ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst531
  all_goals try rfl

def inst534 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+24))},rip := s.rip+4}

theorem at_inst534 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 534) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 24}), 4⟩] s (inst534 s) := by
  apply wrapperAt e.geometry (size os _) 534 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst534
  all_goals try rfl

def inst538 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+24) s.regs.rax,rip := s.rip+4}

theorem at_inst538 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 538) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩] s (inst538 s) := by
  apply wrapperAt e.geometry (size os _) 538 ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst538
  all_goals try rfl

def inst542 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+104)

theorem at_inst542 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 542) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 104), 2⟩] s (inst542 s) := by
  apply wrapperAt e.geometry (size os _) 542 ⟨.jmp (.rel 104), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst542
  all_goals try rfl

def inst544 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 544) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) 544 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst544
  all_goals try rfl

def inst547 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12},rip := s.rip+3}

theorem at_inst547 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 547) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩] s (inst547 s) := by
  apply wrapperAt e.geometry (size os _) 547 ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst547
  all_goals try rfl

def inst550 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst550 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 550) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst550 s) := by
  apply wrapperAt e.geometry (size os _) 550 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst550
  all_goals try rfl

def inst560 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+32))},rip := s.rip+5}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 560) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) 560 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst560
  all_goals try rfl

def inst565 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 48 s.flags,rip := s.rip+4}

theorem at_inst565 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 565) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 48), 4⟩] s (inst565 s) := by
  apply wrapperAt e.geometry (size os _) 565 ⟨.bin .cmp .q (.reg .rax) (.imm 48), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst565
  all_goals try rfl

def inst569 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+98) else {s with rip := s.rip+2}

theorem at_inst569 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 569) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 98, 2⟩] s (inst569 s) := by
  apply wrapperAt e.geometry (size os _) 569 ⟨.jcc .b 98, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst569
  all_goals try rfl

def inst571 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 5},rip := s.rip+5}

theorem at_inst571 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 571) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 5), 5⟩] s (inst571 s) := by
  apply wrapperAt e.geometry (size os _) 571 ⟨.mov .d (.reg .rdi) (.imm 5), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst571
  all_goals try rfl

def inst576 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 48},rip := s.rip+5}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 576) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 48), 5⟩] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) 576 ⟨.mov .d (.reg .rsi) (.imm 48), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst576
  all_goals try rfl

def inst581 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst581 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 581) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst581 s) := by
  apply wrapperAt e.geometry (size os _) 581 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst581
  all_goals try rfl

def inst586 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst586 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 586) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst586 s) := by
  apply wrapperAt e.geometry (size os _) 586 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst586
  all_goals try rfl

def inst591 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst591 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 591) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst591 s) := by
  apply wrapperAt e.geometry (size os _) 591 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst591
  all_goals try rfl

def inst594 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst594 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 594) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst594 s) := by
  apply wrapperAt e.geometry (size os _) 594 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst594
  all_goals try rfl

def inst599 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst599 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 599) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst599 s) := by
  apply wrapperAt e.geometry (size os _) 599 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst599
  all_goals try rfl

def inst609 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst609 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 609) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst609 s) := by
  apply wrapperAt e.geometry (size os _) 609 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst609
  all_goals try rfl

def inst612 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+55) else {s with rip := s.rip+2}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 612) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 55, 2⟩] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) 612 ⟨.jcc .ne 55, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst612
  all_goals try rfl

def inst614 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+80))},rip := s.rip+5}

theorem at_inst614 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 614) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst614 s) := by
  apply wrapperAt e.geometry (size os _) 614 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst614
  all_goals try rfl

def inst619 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r14)},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst619 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 619) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst619 s) := by
  apply wrapperAt e.geometry (size os _) 619 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst619
  all_goals try rfl

def inst622 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rax},rip := s.rip+3}

theorem at_inst622 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 622) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩] s (inst622 s) := by
  apply wrapperAt e.geometry (size os _) 622 ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst622
  all_goals try rfl

def inst625 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst625 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 625) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst625 s) := by
  apply wrapperAt e.geometry (size os _) 625 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst625
  all_goals try rfl

def inst628 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx},rip := s.rip+3}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 628) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) 628 ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst628
  all_goals try rfl

def inst631 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rbp+16)},rip := s.rip+4}

theorem at_inst631 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 631) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rbp, disp := 16}, 4⟩] s (inst631 s) := by
  apply wrapperAt e.geometry (size os _) 631 ⟨.lea .q .rdx {base := some .rbp, disp := 16}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst631
  all_goals try rfl

end Quic.ConnTell.X86_64
