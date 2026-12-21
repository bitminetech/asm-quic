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

def inst414 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst414 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 414) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .r13), 3⟩] s (inst414 s) := by
  apply wrapperAt e.geometry (size os _) 414 ⟨.bin .cmp .q (.reg .r8) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst414
  all_goals try rfl

def inst417 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+(-96)) else {s with rip := s.rip+2}

theorem at_inst417 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 417) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae (-96), 2⟩] s (inst417 s) := by
  apply wrapperAt e.geometry (size os _) 417 ⟨.jcc .ae (-96), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst417
  all_goals try rfl

def inst419 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r8},rip := s.rip+3}

theorem at_inst419 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 419) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩] s (inst419 s) := by
  apply wrapperAt e.geometry (size os _) 419 ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst419
  all_goals try rfl

def inst422 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r9 := (s.regs.r9 <<< 4)},flags := Flags.shiftFlags .shl .q s.regs.r9 (s.regs.r9 <<< 4) 4 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst422 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 422) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩] s (inst422 s) := by
  apply wrapperAt e.geometry (size os _) 422 ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst422
  all_goals try rfl

def inst426 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (s.regs.r9+s.regs.r12)},flags := Flags.add .q s.regs.r9 s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst426 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 426) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r9) (.reg .r12), 3⟩] s (inst426 s) := by
  apply wrapperAt e.geometry (size os _) 426 ⟨.bin .add .q (.reg .r9) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst426
  all_goals try rfl

def inst429 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := (s.mem.readSize .q s.regs.r9)},rip := s.rip+3}

theorem at_inst429 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 429) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩] s (inst429 s) := by
  apply wrapperAt e.geometry (size os _) 429 ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst429
  all_goals try rfl

def inst432 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := (s.mem.readSize .q (s.regs.r9+8))},rip := s.rip+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 432) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 8}), 4⟩] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) 432 ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst432
  all_goals try rfl

def inst436 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := (s.regs.r8+1)},flags := Flags.inc .q s.regs.r8 s.flags,rip := s.rip+3}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 436) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r8), 3⟩] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) 436 ⟨.un .inc .q (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst436
  all_goals try rfl

def inst439 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.r10 s.flags,rip := s.rip+3}

theorem at_inst439 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 439) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩] s (inst439 s) := by
  apply wrapperAt e.geometry (size os _) 439 ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst439
  all_goals try rfl

def inst442 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-30)) else {s with rip := s.rip+2}

theorem at_inst442 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 442) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-30), 2⟩] s (inst442 s) := by
  apply wrapperAt e.geometry (size os _) 442 ⟨.jcc .b (-30), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst442
  all_goals try rfl

def inst444 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.r11 s.flags,rip := s.rip+3}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 444) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) 444 ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst444
  all_goals try rfl

def inst447 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2+(-35)) else {s with rip := s.rip+2}

theorem at_inst447 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 447) :
    Path engine os.profile a.b [observe s ⟨.jcc .a (-35), 2⟩] s (inst447 s) := by
  apply wrapperAt e.geometry (size os _) 447 ⟨.jcc .a (-35), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst447
  all_goals try rfl

def inst449 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 1),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rsp+16)) ||| 1) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst449 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 449) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 6⟩] s (inst449 s) := by
  apply wrapperAt e.geometry (size os _) 449 ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst449
  all_goals try rfl

def inst455 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.rcx},rip := s.rip+3}

theorem at_inst455 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 455) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩] s (inst455 s) := by
  apply wrapperAt e.geometry (size os _) 455 ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst455
  all_goals try rfl

def inst458 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r9 := (s.regs.r9 >>> 24)},flags := Flags.shiftFlags .shr .q s.regs.r9 (s.regs.r9 >>> 24) 24 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst458 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 458) :
    Path engine os.profile a.b [observe s ⟨.shift .shr .q (.reg .r9) (.imm8 24), 4⟩] s (inst458 s) := by
  apply wrapperAt e.geometry (size os _) 458 ⟨.shift .shr .q (.reg .r9) (.imm8 24), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst458
  all_goals try rfl

def inst462 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (Value.trunc .b s.regs.r9 &&& 2) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst462 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 462) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .r9) (.imm 2), 4⟩] s (inst462 s) := by
  apply wrapperAt e.geometry (size os _) 462 ⟨.bin .test .b (.reg .r9) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst462
  all_goals try rfl

def inst466 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+6) else {s with rip := s.rip+2}

theorem at_inst466 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 466) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 6, 2⟩] s (inst466 s) := by
  apply wrapperAt e.geometry (size os _) 466 ⟨.jcc .e 6, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst466
  all_goals try rfl

def inst468 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 2),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rsp+16)) ||| 2) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 468) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 2), 6⟩] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) 468 ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 2), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst468
  all_goals try rfl

def inst474 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r12+8)) s.flags,rip := s.rip+5}

theorem at_inst474 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 474) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r12, disp := 8}), 5⟩] s (inst474 s) := by
  apply wrapperAt e.geometry (size os _) 474 ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r12, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst474
  all_goals try rfl

def inst479 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+15) else {s with rip := s.rip+2}

theorem at_inst479 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 479) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 15, 2⟩] s (inst479 s) := by
  apply wrapperAt e.geometry (size os _) 479 ⟨.jcc .ne 15, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst479
  all_goals try rfl

def inst481 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 4),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rsp+16)) ||| 4) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst481 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 481) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 6⟩] s (inst481 s) := by
  apply wrapperAt e.geometry (size os _) 481 ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst481
  all_goals try rfl

def inst487 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (s.mem.readSize .q (s.regs.rax+8))},rip := s.rip+4}

theorem at_inst487 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 487) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rax, disp := 8}), 4⟩] s (inst487 s) := by
  apply wrapperAt e.geometry (size os _) 487 ⟨.mov .q (.reg .r9) (.mem {base := some .rax, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst487
  all_goals try rfl

def inst491 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.r9,rip := s.rip+5}

theorem at_inst491 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 491) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r9), 5⟩] s (inst491 s) := by
  apply wrapperAt e.geometry (size os _) 491 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r9), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst491
  all_goals try rfl

def inst496 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rcx &&& 67108864) s.undefBit.1 s.flags,rip := s.rip+7}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 496) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rcx) (.imm 67108864), 7⟩] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) 496 ⟨.bin .test .q (.reg .rcx) (.imm 67108864), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst496
  all_goals try rfl

def inst503 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+8) else {s with rip := s.rip+2}

theorem at_inst503 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 503) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 8, 2⟩] s (inst503 s) := by
  apply wrapperAt e.geometry (size os _) 503 ⟨.jcc .e 8, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst503
  all_goals try rfl

def inst505 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rax+16) ((s.mem.readSize .q (s.regs.rax+16)) ||| 134217728),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rax+16)) ||| 134217728) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst505 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 505) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rax, disp := 16}) (.imm 134217728), 8⟩] s (inst505 s) := by
  apply wrapperAt e.geometry (size os _) 505 ⟨.bin .or .q (.mem {base := some .rax, disp := 16}) (.imm 134217728), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst505
  all_goals try rfl

end Quic.OnAck.X86_64
