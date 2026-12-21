import Proofs.QuicV3X86_64Width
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

def inst390 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 0 s.flags,rip := s.rip+6}

theorem at_inst390 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 390) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩] s (inst390 s) := by
  apply wrapperAt e.geometry (size os _) 390 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst390
  all_goals try rfl

def inst396 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+208) else {s with rip := s.rip+6}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 396) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 208, 6⟩] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) 396 ⟨.jcc .e 208, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst396
  all_goals try rfl

def inst402 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp},rip := s.rip+3}

theorem at_inst402 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 402) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (inst402 s) := by
  apply wrapperAt e.geometry (size os _) 402 ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst402
  all_goals try rfl

def inst405 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12},rip := s.rip+3}

theorem at_inst405 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 405) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩] s (inst405 s) := by
  apply wrapperAt e.geometry (size os _) 405 ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst405
  all_goals try rfl

def inst408 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi s.regs.rsi s.flags,rip := s.rip+3}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 408) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) 408 ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst408
  all_goals try rfl

def inst411 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+85) else {s with rip := s.rip+2}

theorem at_inst411 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 411) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 85, 2⟩] s (inst411 s) := by
  apply wrapperAt e.geometry (size os _) 411 ⟨.jcc .ae 85, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst411
  all_goals try rfl

def inst413 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rdi,rip := s.rip+5}

theorem at_inst413 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 413) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩] s (inst413 s) := by
  apply wrapperAt e.geometry (size os _) 413 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst413
  all_goals try rfl

def inst418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsi},rip := s.rip+3}

theorem at_inst418 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 418) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩] s (inst418 s) := by
  apply wrapperAt e.geometry (size os _) 418 ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst418
  all_goals try rfl

def inst421 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := (s.regs.r8-s.regs.rdi)},flags := Flags.sub .q s.regs.r8 s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst421 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 421) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩] s (inst421 s) := by
  apply wrapperAt e.geometry (size os _) 421 ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst421
  all_goals try rfl

def inst424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 16},rip := s.rip+5}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 424) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rcx) (.imm 16), 5⟩] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) 424 ⟨.mov .d (.reg .rcx) (.imm 16), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst424
  all_goals try rfl

def inst429 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst429 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 429) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩] s (inst429 s) := by
  apply wrapperAt e.geometry (size os _) 429 ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst429
  all_goals try rfl

def inst432 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := if Cc.a.eval s.flags then s.regs.rcx else s.regs.r8},rip := s.rip+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 432) :
    Path engine os.profile a.b [observe s ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) 432 ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst432
  all_goals try rfl

def inst436 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.r8,rip := s.rip+5}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 436) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) 436 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst436
  all_goals try rfl

def inst441 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst441 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 441) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] s (inst441 s) := by
  apply wrapperAt e.geometry (size os _) 441 ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst441
  all_goals try rfl

def inst444 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rdi+s.regs.r9))},rip := s.rip+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 444) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) 444 ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst444
  all_goals try rfl

def inst448 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r9+32) (Value.trunc .b s.regs.rax),rip := s.rip+5}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 448) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) 448 ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst448
  all_goals try rfl

def inst453 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (s.regs.r9+1)},flags := Flags.inc .q s.regs.r9 s.flags,rip := s.rip+3}

theorem at_inst453 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 453) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r9), 3⟩] s (inst453 s) := by
  apply wrapperAt e.geometry (size os _) 453 ⟨.un .inc .q (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst453
  all_goals try rfl

def inst456 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags,rip := s.rip+3}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 456) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) 456 ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst456
  all_goals try rfl

def inst459 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-17)) else {s with rip := s.rip+2}

theorem at_inst459 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 459) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-17), 2⟩] s (inst459 s) := by
  apply wrapperAt e.geometry (size os _) 459 ⟨.jcc .b (-17), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst459
  all_goals try rfl

def inst461 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst461 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 461) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (inst461 s) := by
  apply wrapperAt e.geometry (size os _) 461 ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst461
  all_goals try rfl

def inst466 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst466 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 466) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (inst466 s) := by
  apply wrapperAt e.geometry (size os _) 466 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst466
  all_goals try rfl

def inst471 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst471 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 471) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩] s (inst471 s) := by
  apply wrapperAt e.geometry (size os _) 471 ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst471
  all_goals try rfl

def inst481 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst481 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 481) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst481 s) := by
  apply wrapperAt e.geometry (size os _) 481 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst481
  all_goals try rfl

def inst484 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+12) else {s with rip := s.rip+2}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 484) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 12, 2⟩] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) 484 ⟨.jcc .ne 12, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst484
  all_goals try rfl

def inst486 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+72))},rip := s.rip+5}

theorem at_inst486 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 486) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩] s (inst486 s) := by
  apply wrapperAt e.geometry (size os _) 486 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst486
  all_goals try rfl

def inst491 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+(s.mem.readSize .q (s.regs.rsp+80)))},flags := Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+80)) s.flags,rip := s.rip+5}

theorem at_inst491 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 491) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst491 s) := by
  apply wrapperAt e.geometry (size os _) 491 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst491
  all_goals try rfl

def inst496 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+2)

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 496) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 2), 2⟩] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) 496 ⟨.jmp (.rel 2), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst496
  all_goals try rfl

def inst498 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst498 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 498) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst498 s) := by
  apply wrapperAt e.geometry (size os _) 498 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst498
  all_goals try rfl

def inst500 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 500) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) 500 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst500
  all_goals try rfl

def inst503 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+238) else {s with rip := s.rip+6}

theorem at_inst503 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 503) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 238, 6⟩] s (inst503 s) := by
  apply wrapperAt e.geometry (size os _) 503 ⟨.jcc .e 238, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst503
  all_goals try rfl

def inst509 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rax},rip := s.rip+3}

theorem at_inst509 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 509) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩] s (inst509 s) := by
  apply wrapperAt e.geometry (size os _) 509 ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst509
  all_goals try rfl

def inst512 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rsp+56))},rip := s.rip+5}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 512) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) 512 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst512
  all_goals try rfl

def inst517 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.mem.readSize .q (s.regs.rsp+64))},rip := s.rip+5}

theorem at_inst517 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 517) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (inst517 s) := by
  apply wrapperAt e.geometry (size os _) 517 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst517
  all_goals try rfl

def inst522 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.regs.rcx+2)},flags := Flags.add .q s.regs.rcx 2 s.flags,rip := s.rip+4}

theorem at_inst522 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 522) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rcx) (.imm 2), 4⟩] s (inst522 s) := by
  apply wrapperAt e.geometry (size os _) 522 ⟨.bin .add .q (.reg .rcx) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst522
  all_goals try rfl

def inst526 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := (s.mem.readSize .q (s.regs.rsp+16))},rip := s.rip+5}

theorem at_inst526 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 526) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst526 s) := by
  apply wrapperAt e.geometry (size os _) 526 ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst526
  all_goals try rfl

def inst531 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst531 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 531) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩] s (inst531 s) := by
  apply wrapperAt e.geometry (size os _) 531 ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst531
  all_goals try rfl

def inst534 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+182) else {s with rip := s.rip+6}

theorem at_inst534 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 534) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 182, 6⟩] s (inst534 s) := by
  apply wrapperAt e.geometry (size os _) 534 ⟨.jcc .b 182, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst534
  all_goals try rfl

def inst540 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := (s.regs.r8-s.regs.rcx)},flags := Flags.sub .q s.regs.r8 s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst540 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 540) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩] s (inst540 s) := by
  apply wrapperAt e.geometry (size os _) 540 ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst540
  all_goals try rfl

def inst543 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst543 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 543) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩] s (inst543 s) := by
  apply wrapperAt e.geometry (size os _) 543 ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst543
  all_goals try rfl

def inst546 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+170) else {s with rip := s.rip+6}

theorem at_inst546 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 546) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 170, 6⟩] s (inst546 s) := by
  apply wrapperAt e.geometry (size os _) 546 ⟨.jcc .b 170, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst546
  all_goals try rfl

def inst552 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r8},rip := s.rip+3}

theorem at_inst552 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 552) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩] s (inst552 s) := by
  apply wrapperAt e.geometry (size os _) 552 ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst552
  all_goals try rfl

def inst555 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (s.regs.r9-s.regs.rdx)},flags := Flags.sub .q s.regs.r9 s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst555 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 555) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r9) (.reg .rdx), 3⟩] s (inst555 s) := by
  apply wrapperAt e.geometry (size os _) 555 ⟨.bin .sub .q (.reg .r9) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst555
  all_goals try rfl

def inst558 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.r9,rip := s.rip+5}

theorem at_inst558 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 558) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r9), 5⟩] s (inst558 s) := by
  apply wrapperAt e.geometry (size os _) 558 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r9), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst558
  all_goals try rfl

def inst563 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+24))},rip := s.rip+5}

theorem at_inst563 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 563) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst563 s) := by
  apply wrapperAt e.geometry (size os _) 563 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst563
  all_goals try rfl

def inst568 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 763 s.flags,rip := s.rip+6}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 568) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 763), 6⟩] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) 568 ⟨.bin .cmp .q (.reg .rax) (.imm 763), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst568
  all_goals try rfl

def inst574 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+142) else {s with rip := s.rip+6}

theorem at_inst574 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 574) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 142, 6⟩] s (inst574 s) := by
  apply wrapperAt e.geometry (size os _) 574 ⟨.jcc .ae 142, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst574
  all_goals try rfl

def inst580 (s : Cpu) : Cpu :=
  Quic.V3.X86_64.shifted s .shl .q .rax 4 4

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 580) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) 580 ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  exact Quic.V3.X86_64.shiftStep s live .shl .q .rax (.imm8 4) 4

def inst584 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+(s.mem.readSize .q s.regs.rsp))},flags := Flags.add .q s.regs.rax (s.mem.readSize .q s.regs.rsp) s.flags,rip := s.rip+4}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 584) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) 584 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst584
  all_goals try rfl

def inst588 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rax s.regs.r9,rip := s.rip+3}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 588) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rax}) (.reg .r9), 3⟩] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) 588 ⟨.mov .q (.mem {base := some .rax}) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst588
  all_goals try rfl

def inst591 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+8) s.regs.r8,rip := s.rip+4}

theorem at_inst591 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 591) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .r8), 4⟩] s (inst591 s) := by
  apply wrapperAt e.geometry (size os _) 591 ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .r8), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst591
  all_goals try rfl

def inst595 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) ((s.mem.readSize .q (s.regs.rsp+24))+1),flags := Flags.inc .q (s.mem.readSize .q (s.regs.rsp+24)) s.flags,rip := s.rip+5}

theorem at_inst595 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 595) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst595 s) := by
  apply wrapperAt e.geometry (size os _) 595 ⟨.un .inc .q (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst595
  all_goals try rfl

def inst600 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) ((s.mem.readSize .q (s.regs.rsp+8))-1),flags := Flags.dec .q (s.mem.readSize .q (s.regs.rsp+8)) s.flags,rip := s.rip+5}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 600) :
    Path engine os.profile a.b [observe s ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) 600 ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst600
  all_goals try rfl

def inst605 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-220))

theorem at_inst605 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 605) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-220)), 5⟩] s (inst605 s) := by
  apply wrapperAt e.geometry (size os _) 605 ⟨.jmp (.rel (-220)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst605
  all_goals try rfl

end Quic.FrameAck.X86_64
