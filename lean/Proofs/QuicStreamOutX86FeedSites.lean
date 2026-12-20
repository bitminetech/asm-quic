import Proofs.QuicStreamOutX86Walk

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def inst232 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 232) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) 232 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst232
  all_goals try rfl

def inst234 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst234 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 234) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst234 s) := by
  apply wrapperAt e.geometry (size os _) 234 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst234
  all_goals try rfl

def inst238 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst238 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 238) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst238 s) := by
  apply wrapperAt e.geometry (size os _) 238 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst238
  all_goals try rfl

def inst241 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst241 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 241) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst241 s) := by
  apply wrapperAt e.geometry (size os _) 241 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst241
  all_goals try rfl

def inst246 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst246 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 246) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst246 s) := by
  apply wrapperAt e.geometry (size os _) 246 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst246
  all_goals try rfl

def inst253 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst253 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 253) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst253 s) := by
  apply wrapperAt e.geometry (size os _) 253 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst253
  all_goals try rfl

def inst282 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst282 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 282) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst282 s) := by
  apply wrapperAt e.geometry (size os _) 282 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst282
  all_goals try rfl

def inst284 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst284 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 284) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst284 s) := by
  apply wrapperAt e.geometry (size os _) 284 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst284
  all_goals try rfl

def inst288 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst288 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 288) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst288 s) := by
  apply wrapperAt e.geometry (size os _) 288 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst288
  all_goals try rfl

def inst291 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst291 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 291) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst291 s) := by
  apply wrapperAt e.geometry (size os _) 291 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst291
  all_goals try rfl

def inst296 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst296 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 296) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst296 s) := by
  apply wrapperAt e.geometry (size os _) 296 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst296
  all_goals try rfl

def inst303 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst303 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 303) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst303 s) := by
  apply wrapperAt e.geometry (size os _) 303 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst303
  all_goals try rfl

def inst332 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 332) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) 332 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst332
  all_goals try rfl

def inst334 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst334 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 334) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst334 s) := by
  apply wrapperAt e.geometry (size os _) 334 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst334
  all_goals try rfl

def inst338 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst338 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 338) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst338 s) := by
  apply wrapperAt e.geometry (size os _) 338 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst338
  all_goals try rfl

def inst341 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst341 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 341) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst341 s) := by
  apply wrapperAt e.geometry (size os _) 341 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst341
  all_goals try rfl

def inst346 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst346 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 346) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst346 s) := by
  apply wrapperAt e.geometry (size os _) 346 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst346
  all_goals try rfl

def inst353 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst353 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 353) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst353 s) := by
  apply wrapperAt e.geometry (size os _) 353 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst353
  all_goals try rfl

def inst518 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst518 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 518) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst518 s) := by
  apply wrapperAt e.geometry (size os _) 518 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst518
  all_goals try rfl

def inst520 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 520) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) 520 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst520
  all_goals try rfl

def inst524 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 524) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) 524 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst524
  all_goals try rfl

def inst527 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst527 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 527) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst527 s) := by
  apply wrapperAt e.geometry (size os _) 527 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst527
  all_goals try rfl

def inst532 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 532) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) 532 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst532
  all_goals try rfl

def inst539 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst539 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 539) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst539 s) := by
  apply wrapperAt e.geometry (size os _) 539 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst539
  all_goals try rfl

def inst568 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 568) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) 568 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst568
  all_goals try rfl

def inst570 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst570 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 570) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst570 s) := by
  apply wrapperAt e.geometry (size os _) 570 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst570
  all_goals try rfl

def inst574 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst574 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 574) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst574 s) := by
  apply wrapperAt e.geometry (size os _) 574 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst574
  all_goals try rfl

def inst577 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst577 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 577) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst577 s) := by
  apply wrapperAt e.geometry (size os _) 577 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst577
  all_goals try rfl

def inst582 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst582 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 582) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst582 s) := by
  apply wrapperAt e.geometry (size os _) 582 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst582
  all_goals try rfl

def inst589 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst589 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 589) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst589 s) := by
  apply wrapperAt e.geometry (size os _) 589 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst589
  all_goals try rfl

def inst768 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 768) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) 768 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst768
  all_goals try rfl

def inst770 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst770 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 770) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst770 s) := by
  apply wrapperAt e.geometry (size os _) 770 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst770
  all_goals try rfl

def inst774 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst774 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 774) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst774 s) := by
  apply wrapperAt e.geometry (size os _) 774 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst774
  all_goals try rfl

def inst777 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst777 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 777) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst777 s) := by
  apply wrapperAt e.geometry (size os _) 777 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst777
  all_goals try rfl

def inst782 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst782 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 782) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst782 s) := by
  apply wrapperAt e.geometry (size os _) 782 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst782
  all_goals try rfl

def inst789 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst789 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 789) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst789 s) := by
  apply wrapperAt e.geometry (size os _) 789 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst789
  all_goals try rfl

def inst821 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst821 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 821) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst821 s) := by
  apply wrapperAt e.geometry (size os _) 821 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst821
  all_goals try rfl

def inst823 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst823 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 823) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst823 s) := by
  apply wrapperAt e.geometry (size os _) 823 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst823
  all_goals try rfl

def inst827 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst827 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 827) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst827 s) := by
  apply wrapperAt e.geometry (size os _) 827 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst827
  all_goals try rfl

def inst830 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst830 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 830) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst830 s) := by
  apply wrapperAt e.geometry (size os _) 830 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst830
  all_goals try rfl

def inst835 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst835 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 835) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst835 s) := by
  apply wrapperAt e.geometry (size os _) 835 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst835
  all_goals try rfl

def inst842 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst842 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 842) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst842 s) := by
  apply wrapperAt e.geometry (size os _) 842 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst842
  all_goals try rfl

end Quic.StreamOut.X86_64
