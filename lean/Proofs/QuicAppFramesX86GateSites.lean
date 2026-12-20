import Proofs.QuicAppFramesX86GateLaunch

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

def inst83 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 1,rip := s.rip+9}

theorem at_inst83 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 83) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩] s (inst83 s) := by
  apply wrapperAt e.geometry (size os _) 83 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst83
  all_goals try rfl

def inst92 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst92 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 92) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst92 s) := by
  apply wrapperAt e.geometry (size os _) 92 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst92
  all_goals try rfl

def inst95 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst95 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 95) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst95 s) := by
  apply wrapperAt e.geometry (size os _) 95 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst95
  all_goals try rfl

def inst99 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst99 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 99) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst99 s) := by
  apply wrapperAt e.geometry (size os _) 99 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst99
  all_goals try rfl

def inst104 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst104 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 104) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst104 s) := by
  apply wrapperAt e.geometry (size os _) 104 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst104
  all_goals try rfl

def inst109 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst109 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 109) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst109 s) := by
  apply wrapperAt e.geometry (size os _) 109 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst109
  all_goals try rfl

def inst204 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 0,rip := s.rip+9}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 204) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 9⟩] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) 204 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst204
  all_goals try rfl

def inst213 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst213 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 213) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst213 s) := by
  apply wrapperAt e.geometry (size os _) 213 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst213
  all_goals try rfl

def inst216 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 216) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) 216 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst216
  all_goals try rfl

def inst220 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 220) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) 220 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst220
  all_goals try rfl

def inst225 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst225 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 225) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst225 s) := by
  apply wrapperAt e.geometry (size os _) 225 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst225
  all_goals try rfl

def inst230 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst230 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 230) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst230 s) := by
  apply wrapperAt e.geometry (size os _) 230 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst230
  all_goals try rfl

def inst326 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 1,rip := s.rip+9}

theorem at_inst326 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 326) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩] s (inst326 s) := by
  apply wrapperAt e.geometry (size os _) 326 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst326
  all_goals try rfl

def inst335 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst335 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 335) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst335 s) := by
  apply wrapperAt e.geometry (size os _) 335 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst335
  all_goals try rfl

def inst338 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst338 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 338) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst338 s) := by
  apply wrapperAt e.geometry (size os _) 338 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst338
  all_goals try rfl

def inst342 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst342 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 342) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst342 s) := by
  apply wrapperAt e.geometry (size os _) 342 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst342
  all_goals try rfl

def inst347 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst347 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 347) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst347 s) := by
  apply wrapperAt e.geometry (size os _) 347 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst347
  all_goals try rfl

def inst352 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 352) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) 352 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst352
  all_goals try rfl

def inst515 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 1,rip := s.rip+9}

theorem at_inst515 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 515) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩] s (inst515 s) := by
  apply wrapperAt e.geometry (size os _) 515 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst515
  all_goals try rfl

def inst524 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 524) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) 524 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst524
  all_goals try rfl

def inst527 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst527 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 527) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst527 s) := by
  apply wrapperAt e.geometry (size os _) 527 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst527
  all_goals try rfl

def inst531 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst531 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 531) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst531 s) := by
  apply wrapperAt e.geometry (size os _) 531 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst531
  all_goals try rfl

def inst536 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst536 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 536) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst536 s) := by
  apply wrapperAt e.geometry (size os _) 536 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst536
  all_goals try rfl

def inst541 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst541 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 541) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst541 s) := by
  apply wrapperAt e.geometry (size os _) 541 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst541
  all_goals try rfl

def inst700 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 1,rip := s.rip+9}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 700) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) 700 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst700
  all_goals try rfl

def inst709 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst709 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 709) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst709 s) := by
  apply wrapperAt e.geometry (size os _) 709 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst709
  all_goals try rfl

def inst712 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst712 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 712) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst712 s) := by
  apply wrapperAt e.geometry (size os _) 712 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst712
  all_goals try rfl

def inst716 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst716 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 716) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst716 s) := by
  apply wrapperAt e.geometry (size os _) 716 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst716
  all_goals try rfl

def inst721 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst721 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 721) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst721 s) := by
  apply wrapperAt e.geometry (size os _) 721 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst721
  all_goals try rfl

def inst726 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst726 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 726) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst726 s) := by
  apply wrapperAt e.geometry (size os _) 726 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst726
  all_goals try rfl

end Quic.AppFrames.X86_64
