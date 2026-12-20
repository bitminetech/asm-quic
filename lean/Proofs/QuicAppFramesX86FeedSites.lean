import Proofs.QuicAppFramesX86Walk

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst409 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst409 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 409) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst409 s) := by
  apply wrapperAt e.geometry (size os _) 409 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst409
  all_goals try rfl

def inst411 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst411 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 411) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst411 s) := by
  apply wrapperAt e.geometry (size os _) 411 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst411
  all_goals try rfl

def inst415 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst415 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 415) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst415 s) := by
  apply wrapperAt e.geometry (size os _) 415 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst415
  all_goals try rfl

def inst418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst418 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 418) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst418 s) := by
  apply wrapperAt e.geometry (size os _) 418 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst418
  all_goals try rfl

def inst423 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst423 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 423) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst423 s) := by
  apply wrapperAt e.geometry (size os _) 423 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst423
  all_goals try rfl

def inst430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst430 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 430) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst430 s) := by
  apply wrapperAt e.geometry (size os _) 430 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst430
  all_goals try rfl

def inst598 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst598 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 598) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst598 s) := by
  apply wrapperAt e.geometry (size os _) 598 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst598
  all_goals try rfl

def inst600 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 600) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) 600 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst600
  all_goals try rfl

def inst604 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 604) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) 604 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst604
  all_goals try rfl

def inst607 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst607 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 607) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst607 s) := by
  apply wrapperAt e.geometry (size os _) 607 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst607
  all_goals try rfl

def inst612 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 612) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) 612 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst612
  all_goals try rfl

def inst619 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst619 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 619) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst619 s) := by
  apply wrapperAt e.geometry (size os _) 619 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst619
  all_goals try rfl

def inst783 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst783 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 783) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst783 s) := by
  apply wrapperAt e.geometry (size os _) 783 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst783
  all_goals try rfl

def inst785 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst785 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 785) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst785 s) := by
  apply wrapperAt e.geometry (size os _) 785 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst785
  all_goals try rfl

def inst789 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst789 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 789) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst789 s) := by
  apply wrapperAt e.geometry (size os _) 789 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst789
  all_goals try rfl

def inst792 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 792) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) 792 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst792
  all_goals try rfl

def inst797 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst797 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 797) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst797 s) := by
  apply wrapperAt e.geometry (size os _) 797 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst797
  all_goals try rfl

def inst804 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi},rip := s.rip+3}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 804) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) 804 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst804
  all_goals try rfl

end Quic.AppFrames.X86_64
