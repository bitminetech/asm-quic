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

def inst513 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbx},rip := s.rip+3}

theorem at_inst513 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 513) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩] s (inst513 s) := by
  apply wrapperAt e.geometry (size os _) 513 ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst513
  all_goals try rfl

def inst516 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.regs.rcx-s.regs.r15)},flags := Flags.sub .q s.regs.rcx s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 516) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) 516 ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst516
  all_goals try rfl

def inst519 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax-s.regs.r15)},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst519 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 519) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst519 s) := by
  apply wrapperAt e.geometry (size os _) 519 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst519
  all_goals try rfl

def inst522 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rcx,rip := s.rip+5}

theorem at_inst522 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 522) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩] s (inst522 s) := by
  apply wrapperAt e.geometry (size os _) 522 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst522
  all_goals try rfl

def inst527 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) s.regs.rax,rip := s.rip+5}

theorem at_inst527 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 527) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩] s (inst527 s) := by
  apply wrapperAt e.geometry (size os _) 527 ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst527
  all_goals try rfl

def inst532 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) 1,rip := s.rip+9}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 532) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 1), 9⟩] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) 532 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst532
  all_goals try rfl

def inst541 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst541 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 541) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst541 s) := by
  apply wrapperAt e.geometry (size os _) 541 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst541
  all_goals try rfl

def inst544 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 544) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) 544 ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst544
  all_goals try rfl

def inst554 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-236))

theorem at_inst554 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 554) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-236)), 5⟩] s (inst554 s) := by
  apply wrapperAt e.geometry (size os _) 554 ⟨.jmp (.rel (-236)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst554
  all_goals try rfl

end Quic.OnAck.X86_64
