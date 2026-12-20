import Proofs.QuicOnEEX86ReadHeader

namespace Quic.OnEE.X86_64

open X86
open Quic.Baseline Quic.OnEE.Registered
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

def inst375 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13},rip := s.rip+3}

theorem at_inst375 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 375) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩] s (inst375 s) := by
  apply wrapperAt e.geometry (size os _) 375 ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst375
  all_goals try rfl

def inst378 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst378 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 378) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst378 s) := by
  apply wrapperAt e.geometry (size os _) 378 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst378
  all_goals try rfl

def inst381 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst381 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 381) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩] s (inst381 s) := by
  apply wrapperAt e.geometry (size os _) 381 ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst381
  all_goals try rfl

def inst384 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+158) else {s with rip := s.rip+6}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 384) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 158, 6⟩] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) 384 ⟨.jcc .a 158, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst384
  all_goals try rfl

def inst390 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst390 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 390) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩] s (inst390 s) := by
  apply wrapperAt e.geometry (size os _) 390 ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst390
  all_goals try rfl

def inst394 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rcx},rip := s.rip+3}

theorem at_inst394 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 394) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩] s (inst394 s) := by
  apply wrapperAt e.geometry (size os _) 394 ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst394
  all_goals try rfl

end Quic.OnEE.X86_64
