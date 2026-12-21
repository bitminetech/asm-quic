import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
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
  {s with regs := {s.regs with r14 := s.regs.rcx},rip := s.rip+3}

theorem at_inst20 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 20) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩] s (inst20 s) := by
  apply wrapperAt e.geometry (size os _) 20 ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst20
  all_goals try rfl

def inst23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := (s.mem.readSize .q s.regs.rsi)},rip := s.rip+3}

theorem at_inst23 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (inst23 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst23
  all_goals try rfl

def inst26 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := (s.regs.rbx+s.regs.r15)},flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst26 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 26) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (inst26 s) := by
  apply wrapperAt e.geometry (size os _) 26 ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst26
  all_goals try rfl

def inst29 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := (s.mem.readSize .q (s.regs.rsi+8))},rip := s.rip+4}

theorem at_inst29 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 29) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 8}), 4⟩] s (inst29 s) := by
  apply wrapperAt e.geometry (size os _) 29 ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst29
  all_goals try rfl

def inst33 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsi+16))},rip := s.rip+4}

theorem at_inst33 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 33) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩] s (inst33 s) := by
  apply wrapperAt e.geometry (size os _) 33 ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst33
  all_goals try rfl

def inst37 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+96) s.regs.rax,rip := s.rip+4}

theorem at_inst37 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 37) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 96}) (.reg .rax), 4⟩] s (inst37 s) := by
  apply wrapperAt e.geometry (size os _) 37 ⟨.mov .q (.mem {base := some .r14, disp := 96}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst37
  all_goals try rfl

def inst41 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+104) 0,rip := s.rip+8}

theorem at_inst41 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 41) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 104}) (.imm 0), 8⟩] s (inst41 s) := by
  apply wrapperAt e.geometry (size os _) 41 ⟨.mov .q (.mem {base := some .r14, disp := 104}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst41
  all_goals try rfl

def inst49 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := (s.mem.readSize .q (s.regs.rsi+32))},rip := s.rip+4}

theorem at_inst49 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 49) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 32}), 4⟩] s (inst49 s) := by
  apply wrapperAt e.geometry (size os _) 49 ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst49
  all_goals try rfl

def inst53 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := (s.regs.r12+s.regs.rdx)},flags := Flags.add .q s.regs.r12 s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst53 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 53) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.reg .rdx), 3⟩] s (inst53 s) := by
  apply wrapperAt e.geometry (size os _) 53 ⟨.bin .add .q (.reg .r12) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst53
  all_goals try rfl

def inst56 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+144) s.regs.r8,rip := s.rip+8}

theorem at_inst56 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 56) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .r8), 8⟩] s (inst56 s) := by
  apply wrapperAt e.geometry (size os _) 56 ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .r8), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst56
  all_goals try rfl

def inst64 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+152) s.regs.rdx,rip := s.rip+8}

theorem at_inst64 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 64) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .rdx), 8⟩] s (inst64 s) := by
  apply wrapperAt e.geometry (size os _) 64 ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .rdx), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst64
  all_goals try rfl

def inst72 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.r14+128)},rip := s.rip+7}

theorem at_inst72 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 72) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .r14, disp := 128}, 7⟩] s (inst72 s) := by
  apply wrapperAt e.geometry (size os _) 72 ⟨.lea .q .rax {base := some .r14, disp := 128}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst72
  all_goals try rfl

def inst79 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst79 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 79) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst79 s) := by
  apply wrapperAt e.geometry (size os _) 79 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst79
  all_goals try rfl

def inst83 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdx},rip := s.rip+3}

theorem at_inst83 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 83) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩] s (inst83 s) := by
  apply wrapperAt e.geometry (size os _) 83 ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst83
  all_goals try rfl

def inst86 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsi+24)},flags := Flags.add .q s.regs.rsi 24 s.flags,rip := s.rip+4}

theorem at_inst86 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 86) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩] s (inst86 s) := by
  apply wrapperAt e.geometry (size os _) 86 ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst86
  all_goals try rfl

def inst90 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.r14+64)},rip := s.rip+4}

theorem at_inst90 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 90) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r14, disp := 64}, 4⟩] s (inst90 s) := by
  apply wrapperAt e.geometry (size os _) 90 ⟨.lea .q .rdx {base := some .r14, disp := 64}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst90
  all_goals try rfl

end Quic.FrameAck.X86_64
