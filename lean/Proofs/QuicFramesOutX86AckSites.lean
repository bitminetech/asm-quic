import Proofs.QuicFramesOutAckPlan
import Proofs.QuicFramesOutX86Phase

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

def inst87 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r14+40)},rip := s.rip+4}

theorem at_inst87 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 87) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 40}), 4⟩] s (inst87 s) := by
  apply wrapperAt e.geometry (size os _) 87 ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 40}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst87
  all_goals try rfl

def inst91 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q s.regs.r14 &&& 16) s.undefBit.1 s.flags,rip := s.rip+7}

theorem at_inst91 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 91) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .r14}) (.imm 16), 7⟩] s (inst91 s) := by
  apply wrapperAt e.geometry (size os _) 91 ⟨.bin .test .q (.mem {base := some .r14}) (.imm 16), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst91
  all_goals try rfl

def inst98 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+83) else {s with rip := s.rip+2}

theorem at_inst98 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 98) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 83, 2⟩] s (inst98 s) := by
  apply wrapperAt e.geometry (size os _) 98 ⟨.jcc .ne 83, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst98
  all_goals try rfl

def inst100 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rcx s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 100) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) 100 ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst100
  all_goals try rfl

def inst103 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+499) else {s with rip := s.rip+6}

theorem at_inst103 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 103) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 499, 6⟩] s (inst103 s) := by
  apply wrapperAt e.geometry (size os _) 103 ⟨.jcc .e 499, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst103
  all_goals try rfl

def inst109 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 2 s.flags,rip := s.rip+4}

theorem at_inst109 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 109) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩] s (inst109 s) := by
  apply wrapperAt e.geometry (size os _) 109 ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst109
  all_goals try rfl

def inst113 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+68) else {s with rip := s.rip+2}

theorem at_inst113 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 113) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 68, 2⟩] s (inst113 s) := by
  apply wrapperAt e.geometry (size os _) 113 ⟨.jcc .ne 68, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst113
  all_goals try rfl

def inst115 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r15+208)},rip := s.rip+7}

theorem at_inst115 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 115) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r15, disp := 208}), 7⟩] s (inst115 s) := by
  apply wrapperAt e.geometry (size os _) 115 ⟨.mov .q (.reg .rdx) (.mem {base := some .r15, disp := 208}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst115
  all_goals try rfl

def inst122 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r14+48)) s.flags,rip := s.rip+4}

theorem at_inst122 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 122) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r14, disp := 48}), 4⟩] s (inst122 s) := by
  apply wrapperAt e.geometry (size os _) 122 ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r14, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst122
  all_goals try rfl

def inst126 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+55) else {s with rip := s.rip+2}

theorem at_inst126 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 126) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 55, 2⟩] s (inst126 s) := by
  apply wrapperAt e.geometry (size os _) 126 ⟨.jcc .ae 55, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst126
  all_goals try rfl

end Quic.FramesOut.X86_64
