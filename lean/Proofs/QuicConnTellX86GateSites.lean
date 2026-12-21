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

def inst14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi},rip := s.rip+3}

theorem at_inst14 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 14) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (inst14 s) := by
  apply wrapperAt e.geometry (size os _) 14 ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst14
  all_goals try rfl

def inst17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := (s.mem.readSize .q s.regs.rsi)},rip := s.rip+3}

theorem at_inst17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 17) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (inst17 s) := by
  apply wrapperAt e.geometry (size os _) 17 ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst17
  all_goals try rfl

def inst20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := (s.regs.rbx+s.regs.r15)},flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst20 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 20) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (inst20 s) := by
  apply wrapperAt e.geometry (size os _) 20 ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst20
  all_goals try rfl

def inst23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdx},rip := s.rip+3}

theorem at_inst23 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩] s (inst23 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst23
  all_goals try rfl

def inst26 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.regs.rcx},rip := s.rip+3}

theorem at_inst26 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 26) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩] s (inst26 s) := by
  apply wrapperAt e.geometry (size os _) 26 ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst26
  all_goals try rfl

def inst29 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+72))},rip := s.rip+4}

theorem at_inst29 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 29) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩] s (inst29 s) := by
  apply wrapperAt e.geometry (size os _) 29 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst29
  all_goals try rfl

def inst33 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 2) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst33 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 33) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩] s (inst33 s) := by
  apply wrapperAt e.geometry (size os _) 33 ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst33
  all_goals try rfl

def inst39 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+238) else {s with rip := s.rip+6}

theorem at_inst39 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 39) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 238, 6⟩] s (inst39 s) := by
  apply wrapperAt e.geometry (size os _) 39 ⟨.jcc .e 238, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst39
  all_goals try rfl

def inst45 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst45 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 45) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩] s (inst45 s) := by
  apply wrapperAt e.geometry (size os _) 45 ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst45
  all_goals try rfl

def inst51 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+226) else {s with rip := s.rip+6}

theorem at_inst51 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 51) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 226, 6⟩] s (inst51 s) := by
  apply wrapperAt e.geometry (size os _) 51 ⟨.jcc .ne 226, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst51
  all_goals try rfl

def inst57 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 2 s.flags,rip := s.rip+5}

theorem at_inst57 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 57) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩] s (inst57 s) := by
  apply wrapperAt e.geometry (size os _) 57 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst57
  all_goals try rfl

def inst62 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+215) else {s with rip := s.rip+6}

theorem at_inst62 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 62) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 215, 6⟩] s (inst62 s) := by
  apply wrapperAt e.geometry (size os _) 62 ⟨.jcc .ne 215, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst62
  all_goals try rfl

end Quic.ConnTell.X86_64
