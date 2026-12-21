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

def inst314 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) 0,rip := s.rip+9}

theorem at_inst314 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 314) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩] s (inst314 s) := by
  apply wrapperAt e.geometry (size os _) 314 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst314
  all_goals try rfl

def inst323 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.mem.readSize .q (s.regs.rsp+8))},rip := s.rip+5}

theorem at_inst323 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 323) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst323 s) := by
  apply wrapperAt e.geometry (size os _) 323 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst323
  all_goals try rfl

def inst328 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi (s.mem.readSize .q (s.regs.rbx+2216)) s.flags,rip := s.rip+7}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 328) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rbx, disp := 2216}), 7⟩] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) 328 ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rbx, disp := 2216}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst328
  all_goals try rfl

def inst335 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+218) else {s with rip := s.rip+6}

theorem at_inst335 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 335) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 218, 6⟩] s (inst335 s) := by
  apply wrapperAt e.geometry (size os _) 335 ⟨.jcc .ae 218, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst335
  all_goals try rfl

def inst341 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rdi,rip := s.rip+5}

theorem at_inst341 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 341) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩] s (inst341 s) := by
  apply wrapperAt e.geometry (size os _) 341 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst341
  all_goals try rfl

def inst346 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst346 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 346) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst346 s) := by
  apply wrapperAt e.geometry (size os _) 346 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst346
  all_goals try rfl

def inst349 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst349 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 349) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩] s (inst349 s) := by
  apply wrapperAt e.geometry (size os _) 349 ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst349
  all_goals try rfl

def inst354 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+88)},rip := s.rip+5}

theorem at_inst354 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 354) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩] s (inst354 s) := by
  apply wrapperAt e.geometry (size os _) 354 ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst354
  all_goals try rfl

def inst364 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+88))},rip := s.rip+5}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 364) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) 364 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst364
  all_goals try rfl

def inst369 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r15)},flags := Flags.add .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst369 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 369) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩] s (inst369 s) := by
  apply wrapperAt e.geometry (size os _) 369 ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst369
  all_goals try rfl

def inst372 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) ((s.mem.readSize .q (s.regs.rsp+8))+1),flags := Flags.inc .q (s.mem.readSize .q (s.regs.rsp+8)) s.flags,rip := s.rip+5}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 372) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) 372 ⟨.un .inc .q (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst372
  all_goals try rfl

def inst377 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rax+16))},rip := s.rip+4}

theorem at_inst377 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 377) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩] s (inst377 s) := by
  apply wrapperAt e.geometry (size os _) 377 ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst377
  all_goals try rfl

def inst381 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rcx &&& 16777216) s.undefBit.1 s.flags,rip := s.rip+7}

theorem at_inst381 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 381) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rcx) (.imm 16777216), 7⟩] s (inst381 s) := by
  apply wrapperAt e.geometry (size os _) 381 ⟨.bin .test .q (.reg .rcx) (.imm 16777216), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst381
  all_goals try rfl

def inst388 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+(-67)) else {s with rip := s.rip+2}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 388) :
    Path engine os.profile a.b [observe s ⟨.jcc .e (-67), 2⟩] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) 388 ⟨.jcc .e (-67), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst388
  all_goals try rfl

def inst390 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rcx},rip := s.rip+3}

theorem at_inst390 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 390) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩] s (inst390 s) := by
  apply wrapperAt e.geometry (size os _) 390 ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst390
  all_goals try rfl

def inst393 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rdx := (s.regs.rdx >>> 16)},flags := Flags.shiftFlags .shr .q s.regs.rdx (s.regs.rdx >>> 16) 16 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst393 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 393) :
    Path engine os.profile a.b [observe s ⟨.shift .shr .q (.reg .rdx) (.imm8 16), 4⟩] s (inst393 s) := by
  apply wrapperAt e.geometry (size os _) 393 ⟨.shift .shr .q (.reg .rdx) (.imm8 16), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst393
  all_goals try rfl

def inst397 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := (Value.trunc .d (Value.trunc .d s.regs.rdx &&& 255))},flags := Flags.logic .d (Value.trunc .d s.regs.rdx &&& 255) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst397 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 397) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rdx) (.imm 255), 6⟩] s (inst397 s) := by
  apply wrapperAt e.geometry (size os _) 397 ⟨.bin .and .d (.reg .rdx) (.imm 255), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst397
  all_goals try rfl

def inst403 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.rbp s.flags,rip := s.rip+3}

theorem at_inst403 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 403) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩] s (inst403 s) := by
  apply wrapperAt e.geometry (size os _) 403 ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst403
  all_goals try rfl

def inst406 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-85)) else {s with rip := s.rip+2}

theorem at_inst406 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 406) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (-85), 2⟩] s (inst406 s) := by
  apply wrapperAt e.geometry (size os _) 406 ⟨.jcc .ne (-85), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst406
  all_goals try rfl

def inst408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.mem.readSize .q s.regs.rax)},rip := s.rip+3}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 408) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rax}), 3⟩] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) 408 ⟨.mov .q (.reg .rdx) (.mem {base := some .rax}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst408
  all_goals try rfl

def inst411 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r8 := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst411 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 411) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩] s (inst411 s) := by
  apply wrapperAt e.geometry (size os _) 411 ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst411
  all_goals try rfl

end Quic.OnAck.X86_64
