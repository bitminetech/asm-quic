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

def inst283 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 1) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst283 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 283) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 1), 8⟩] s (inst283 s) := by
  apply wrapperAt e.geometry (size os _) 283 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 1), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst283
  all_goals try rfl

def inst291 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+106) else {s with rip := s.rip+2}

theorem at_inst291 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 291) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 106, 2⟩] s (inst291 s) := by
  apply wrapperAt e.geometry (size os _) 291 ⟨.jcc .e 106, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst291
  all_goals try rfl

def inst293 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 2 s.flags,rip := s.rip+5}

theorem at_inst293 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 293) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩] s (inst293 s) := by
  apply wrapperAt e.geometry (size os _) 293 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst293
  all_goals try rfl

def inst298 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+99) else {s with rip := s.rip+2}

theorem at_inst298 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 298) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 99, 2⟩] s (inst298 s) := by
  apply wrapperAt e.geometry (size os _) 298 ⟨.jcc .ne 99, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst298
  all_goals try rfl

def inst300 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := (s.mem.readSize .q (s.regs.rbx+2184))},rip := s.rip+7}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 300) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rbx, disp := 2184}), 7⟩] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) 300 ⟨.mov .q (.reg .rbp) (.mem {base := some .rbx, disp := 2184}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst300
  all_goals try rfl

def inst307 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp (-1) s.flags,rip := s.rip+4}

theorem at_inst307 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 307) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm (-1)), 4⟩] s (inst307 s) := by
  apply wrapperAt e.geometry (size os _) 307 ⟨.bin .cmp .q (.reg .rbp) (.imm (-1)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst307
  all_goals try rfl

def inst311 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+86) else {s with rip := s.rip+2}

theorem at_inst311 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 311) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 86, 2⟩] s (inst311 s) := by
  apply wrapperAt e.geometry (size os _) 311 ⟨.jcc .e 86, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst311
  all_goals try rfl

def inst313 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp},rip := s.rip+3}

theorem at_inst313 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 313) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (inst313 s) := by
  apply wrapperAt e.geometry (size os _) 313 ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst313
  all_goals try rfl

def inst316 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi,rip := s.rip+5}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 316) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) 316 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst316
  all_goals try rfl

def inst321 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.r15+928)},rip := s.rip+7}

theorem at_inst321 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 321) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩] s (inst321 s) := by
  apply wrapperAt e.geometry (size os _) 321 ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst321
  all_goals try rfl

def inst328 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 328) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) 328 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst328
  all_goals try rfl

def inst333 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst333 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 333) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩] s (inst333 s) := by
  apply wrapperAt e.geometry (size os _) 333 ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst333
  all_goals try rfl

def inst343 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+56))},rip := s.rip+5}

theorem at_inst343 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 343) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst343 s) := by
  apply wrapperAt e.geometry (size os _) 343 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst343
  all_goals try rfl

def inst348 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.r15+s.regs.rax)},rip := s.rip+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 348) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) 348 ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst348
  all_goals try rfl

def inst352 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := (s.mem.readSize .q (s.regs.rax+24))},rip := s.rip+4}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 352) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rax, disp := 24}), 4⟩] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) 352 ⟨.mov .q (.reg .rbp) (.mem {base := some .rax, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst352
  all_goals try rfl

def inst356 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbx},rip := s.rip+3}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 356) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) 356 ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst356
  all_goals try rfl

def inst359 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.regs.rcx-s.regs.r15)},flags := Flags.sub .q s.regs.rcx s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst359 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 359) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩] s (inst359 s) := by
  apply wrapperAt e.geometry (size os _) 359 ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst359
  all_goals try rfl

def inst362 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rcx,rip := s.rip+5}

theorem at_inst362 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 362) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩] s (inst362 s) := by
  apply wrapperAt e.geometry (size os _) 362 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst362
  all_goals try rfl

def inst367 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q s.regs.r12)},rip := s.rip+4}

theorem at_inst367 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 367) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r12}), 4⟩] s (inst367 s) := by
  apply wrapperAt e.geometry (size os _) 367 ⟨.mov .q (.reg .rcx) (.mem {base := some .r12}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst367
  all_goals try rfl

def inst371 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rcx,rip := s.rip+5}

theorem at_inst371 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 371) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩] s (inst371 s) := by
  apply wrapperAt e.geometry (size os _) 371 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst371
  all_goals try rfl

def inst376 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 376) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) 376 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst376
  all_goals try rfl

def inst379 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst379 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 379) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (inst379 s) := by
  apply wrapperAt e.geometry (size os _) 379 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst379
  all_goals try rfl

def inst384 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r14},rip := s.rip+3}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 384) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) 384 ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst384
  all_goals try rfl

def inst387 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.regs.rsp+72)},rip := s.rip+5}

theorem at_inst387 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 387) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 72}, 5⟩] s (inst387 s) := by
  apply wrapperAt e.geometry (size os _) 387 ⟨.lea .q .rcx {base := some .rsp, disp := 72}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst387
  all_goals try rfl

def inst397 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+(-92))

theorem at_inst397 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 397) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-92)), 2⟩] s (inst397 s) := by
  apply wrapperAt e.geometry (size os _) 397 ⟨.jmp (.rel (-92)), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst397
  all_goals try rfl

end Quic.ConnTell.X86_64
