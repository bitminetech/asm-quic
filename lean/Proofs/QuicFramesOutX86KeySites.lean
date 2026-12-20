import Proofs.QuicFramesOutX86ThroughSpace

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

def inst501 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+136)},rip := s.rip+8}

theorem at_inst501 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 501) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩] s (inst501 s) := by
  apply wrapperAt e.geometry (size os _) 501 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst501
  all_goals try rfl

def inst509 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx+s.regs.rax},rip := s.rip+4}

theorem at_inst509 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 509) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (inst509 s) := by
  apply wrapperAt e.geometry (size os _) 509 ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst509
  all_goals try rfl

def inst513 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q s.regs.rax &&& 2) s.undefBit.1 s.flags,rip := s.rip+7}

theorem at_inst513 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 513) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rax}) (.imm 2), 7⟩] s (inst513 s) := by
  apply wrapperAt e.geometry (size os _) 513 ⟨.bin .test .q (.mem {base := some .rax}) (.imm 2), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst513
  all_goals try rfl

def inst520 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+716) else {s with rip := s.rip+6}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 520) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 716, 6⟩] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) 520 ⟨.jcc .ne 716, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst520
  all_goals try rfl

def inst566 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+136)},rip := s.rip+8}

theorem at_inst566 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 566) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩] s (inst566 s) := by
  apply wrapperAt e.geometry (size os _) 566 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst566
  all_goals try rfl

def inst574 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx+s.regs.rax},rip := s.rip+4}

theorem at_inst574 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 574) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (inst574 s) := by
  apply wrapperAt e.geometry (size os _) 574 ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst574
  all_goals try rfl

def inst578 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q s.regs.rax},rip := s.rip+3}

theorem at_inst578 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 578) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩] s (inst578 s) := by
  apply wrapperAt e.geometry (size os _) 578 ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst578
  all_goals try rfl

def inst581 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rcx &&& 255) &&& 2) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst581 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 581) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩] s (inst581 s) := by
  apply wrapperAt e.geometry (size os _) 581 ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst581
  all_goals try rfl

def inst584 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 584) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 9, 2⟩] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) 584 ⟨.jcc .e 9, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst584
  all_goals try rfl

def inst586 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rcx &&& 255) &&& 4) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst586 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 586) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩] s (inst586 s) := by
  apply wrapperAt e.geometry (size os _) 586 ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst586
  all_goals try rfl

def inst589 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+647) else {s with rip := s.rip+6}

theorem at_inst589 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 589) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 647, 6⟩] s (inst589 s) := by
  apply wrapperAt e.geometry (size os _) 589 ⟨.jcc .e 647, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst589
  all_goals try rfl

end Quic.FramesOut.X86_64
