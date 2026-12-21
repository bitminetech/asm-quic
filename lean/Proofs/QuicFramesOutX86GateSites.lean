import Proofs.QuicFramesOutX86GateExit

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

def inst628 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) 1,rip := s.rip+9}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 628) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 1), 9⟩] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) 628 ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst628
  all_goals try rfl

def inst637 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst637 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 637) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst637 s) := by
  apply wrapperAt e.geometry (size os _) 637 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst637
  all_goals try rfl

def inst640 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q s.regs.rsp},rip := s.rip+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 640) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) 640 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst640
  all_goals try rfl

def inst644 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+40},flags := Flags.add .q s.regs.rsi 40 s.flags,rip := s.rip+4}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 644) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsi) (.imm 40), 4⟩] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) 644 ⟨.bin .add .q (.reg .rsi) (.imm 40), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst644
  all_goals try rfl

def inst648 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r14},rip := s.rip+3}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 648) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r14}, 3⟩] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) 648 ⟨.lea .q .rdx {base := some .r14}, 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst648
  all_goals try rfl

def inst651 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst651 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 651) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 112}, 5⟩] s (inst651 s) := by
  apply wrapperAt e.geometry (size os _) 651 ⟨.lea .q .rcx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst651
  all_goals try rfl

def inst656 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+120},rip := s.rip+5}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 656) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 120}, 5⟩] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) 656 ⟨.lea .q .r8 {base := some .rsp, disp := 120}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst656
  all_goals try rfl

def inst1161 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) 0,rip := s.rip+9}

theorem at_inst1161 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1161) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 0), 9⟩] s (inst1161 s) := by
  apply wrapperAt e.geometry (size os _) 1161 ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1161
  all_goals try rfl

def inst1170 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst1170 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1170) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst1170 s) := by
  apply wrapperAt e.geometry (size os _) 1170 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1170
  all_goals try rfl

def inst1173 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q s.regs.rsp},rip := s.rip+4}

theorem at_inst1173 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1173) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩] s (inst1173 s) := by
  apply wrapperAt e.geometry (size os _) 1173 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1173
  all_goals try rfl

def inst1177 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+40},flags := Flags.add .q s.regs.rsi 40 s.flags,rip := s.rip+4}

theorem at_inst1177 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1177) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsi) (.imm 40), 4⟩] s (inst1177 s) := by
  apply wrapperAt e.geometry (size os _) 1177 ⟨.bin .add .q (.reg .rsi) (.imm 40), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1177
  all_goals try rfl

def inst1181 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r14},rip := s.rip+3}

theorem at_inst1181 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1181) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r14}, 3⟩] s (inst1181 s) := by
  apply wrapperAt e.geometry (size os _) 1181 ⟨.lea .q .rdx {base := some .r14}, 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1181
  all_goals try rfl

def inst1184 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst1184 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1184) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 112}, 5⟩] s (inst1184 s) := by
  apply wrapperAt e.geometry (size os _) 1184 ⟨.lea .q .rcx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1184
  all_goals try rfl

def inst1189 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+120},rip := s.rip+5}

theorem at_inst1189 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1189) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 120}, 5⟩] s (inst1189 s) := by
  apply wrapperAt e.geometry (size os _) 1189 ⟨.lea .q .r8 {base := some .rsp, disp := 120}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1189
  all_goals try rfl

end Quic.FramesOut.X86_64
