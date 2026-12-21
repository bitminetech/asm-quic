import Proofs.QuicFramesOutX86CheckCrypto

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst696 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-11},flags := Flags.sub .q s.regs.rdx 11 s.flags,rip := s.rip+4}

theorem at_inst696 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 696) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rdx) (.imm 11), 4⟩] s (inst696 s) := by
  apply wrapperAt e.geometry (size os _) 696 ⟨.bin .sub .q (.reg .rdx) (.imm 11), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst696
  all_goals try rfl

def inst700 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r14+384)},rip := s.rip+7}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 700) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 384}), 7⟩] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) 700 ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 384}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst700
  all_goals try rfl

def inst707 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.r14+376)},rip := s.rip+7}

theorem at_inst707 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 707) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .r14, disp := 376}), 7⟩] s (inst707 s) := by
  apply wrapperAt e.geometry (size os _) 707 ⟨.mov .q (.reg .r8) (.mem {base := some .r14, disp := 376}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst707
  all_goals try rfl

def inst714 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8-s.regs.rcx},flags := Flags.sub .q s.regs.r8 s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst714 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 714) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩] s (inst714 s) := by
  apply wrapperAt e.geometry (size os _) 714 ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst714
  all_goals try rfl

def inst717 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst717 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 717) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩] s (inst717 s) := by
  apply wrapperAt e.geometry (size os _) 717 ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst717
  all_goals try rfl

def inst720 (s : Cpu) : Cpu :=
  if Cc.be.eval s.flags then s.setRipChecked (s.rip+2+3) else {s with rip := s.rip+2}

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 720) :
    Path engine os.profile a.b [observe s ⟨.jcc .be 3, 2⟩] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) 720 ⟨.jcc .be 3, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst720
  all_goals try rfl

def inst722 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rdx},rip := s.rip+3}

theorem at_inst722 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 722) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩] s (inst722 s) := by
  apply wrapperAt e.geometry (size os _) 722 ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst722
  all_goals try rfl

end Quic.FramesOut.X86_64
