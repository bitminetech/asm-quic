import Proofs.QuicPacketBuildFrameGeometry
import Proofs.QuicPacketBuildX86PNPath

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst455 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13},rip := s.rip+3}

theorem at_inst455 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 455) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩] s (inst455 s) := by
  apply wrapperAt e.geometry (size os _) 455 ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst455
  all_goals try rfl

def inst458 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-s.regs.rcx},flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst458 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 458) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩] s (inst458 s) := by
  apply wrapperAt e.geometry (size os _) 458 ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst458
  all_goals try rfl

def inst461 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdx,rip := s.rip+5}

theorem at_inst461 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 461) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩] s (inst461 s) := by
  apply wrapperAt e.geometry (size os _) 461 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst461
  all_goals try rfl

def inst466 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx},rip := s.rip+3}

theorem at_inst466 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 466) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (inst466 s) := by
  apply wrapperAt e.geometry (size os _) 466 ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst466
  all_goals try rfl

def inst469 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r15},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst469 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 469) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst469 s) := by
  apply wrapperAt e.geometry (size os _) 469 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst469
  all_goals try rfl

def inst472 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax,rip := s.rip+5}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 472) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) 472 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst472
  all_goals try rfl

def inst477 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+24)},rip := s.rip+5}

theorem at_inst477 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 477) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst477 s) := by
  apply wrapperAt e.geometry (size os _) 477 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst477
  all_goals try rfl

def inst482 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r15},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst482 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 482) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst482 s) := by
  apply wrapperAt e.geometry (size os _) 482 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst482
  all_goals try rfl

def inst485 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax,rip := s.rip+5}

theorem at_inst485 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 485) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩] s (inst485 s) := by
  apply wrapperAt e.geometry (size os _) 485 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst485
  all_goals try rfl

def inst490 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst490 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 490) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst490 s) := by
  apply wrapperAt e.geometry (size os _) 490 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst490
  all_goals try rfl

def inst493 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst493 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 493) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst493 s) := by
  apply wrapperAt e.geometry (size os _) 493 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst493
  all_goals try rfl

def inst498 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r14},rip := s.rip+3}

theorem at_inst498 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 498) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩] s (inst498 s) := by
  apply wrapperAt e.geometry (size os _) 498 ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst498
  all_goals try rfl

def inst501 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst501 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 501) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst501 s) := by
  apply wrapperAt e.geometry (size os _) 501 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst501
  all_goals try rfl

end Quic.PacketBuild.X86_64
