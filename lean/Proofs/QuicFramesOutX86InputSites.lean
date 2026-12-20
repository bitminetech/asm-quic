import Proofs.QuicFramesOutX86Prologue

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

def inst17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi},rip := s.rip+3}

theorem at_inst17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 17) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (inst17 s) := by
  apply wrapperAt e.geometry (size os _) 17 ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst17
  all_goals try rfl

def inst20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.rsi)},rip := s.rip+3}

theorem at_inst20 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 20) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (inst20 s) := by
  apply wrapperAt e.geometry (size os _) 20 ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst20
  all_goals try rfl

def inst23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.r15},flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst23 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (inst23 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst23
  all_goals try rfl

def inst26 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.mem.readSize .q (s.regs.rsi+8)},rip := s.rip+4}

theorem at_inst26 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 26) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r14) (.mem {base := some .rsi, disp := 8}), 4⟩] s (inst26 s) := by
  apply wrapperAt e.geometry (size os _) 26 ⟨.mov .q (.reg .r14) (.mem {base := some .rsi, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst26
  all_goals try rfl

def inst30 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.regs.r14+s.regs.r15},flags := Flags.add .q s.regs.r14 s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst30 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 30) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r14) (.reg .r15), 3⟩] s (inst30 s) := by
  apply wrapperAt e.geometry (size os _) 30 ⟨.bin .add .q (.reg .r14) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst30
  all_goals try rfl

def inst33 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp) s.regs.rdx,rip := s.rip+4}

theorem at_inst33 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 33) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩] s (inst33 s) := by
  apply wrapperAt e.geometry (size os _) 33 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst33
  all_goals try rfl

def inst37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rdx+32)},rip := s.rip+4}

theorem at_inst37 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 37) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx, disp := 32}), 4⟩] s (inst37 s) := by
  apply wrapperAt e.geometry (size os _) 37 ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst37
  all_goals try rfl

def inst41 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsi+16)},rip := s.rip+4}

theorem at_inst41 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 41) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩] s (inst41 s) := by
  apply wrapperAt e.geometry (size os _) 41 ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst41
  all_goals try rfl

def inst45 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+s.regs.rcx},flags := Flags.add .q s.regs.r12 s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst45 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 45) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.reg .rcx), 3⟩] s (inst45 s) := by
  apply wrapperAt e.geometry (size os _) 45 ⟨.bin .add .q (.reg .r12) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst45
  all_goals try rfl

def inst48 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rcx+1184},rip := s.rip+7}

theorem at_inst48 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 48) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r13 {base := some .rcx, disp := 1184}, 7⟩] s (inst48 s) := by
  apply wrapperAt e.geometry (size os _) 48 ⟨.lea .q .r13 {base := some .rcx, disp := 1184}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst48
  all_goals try rfl

def inst55 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.r12,rip := s.rip+5}

theorem at_inst55 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 55) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r12), 5⟩] s (inst55 s) := by
  apply wrapperAt e.geometry (size os _) 55 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r12), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst55
  all_goals try rfl

def inst60 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.r8,rip := s.rip+5}

theorem at_inst60 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 60) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8), 5⟩] s (inst60 s) := by
  apply wrapperAt e.geometry (size os _) 60 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst60
  all_goals try rfl

end Quic.FramesOut.X86_64
