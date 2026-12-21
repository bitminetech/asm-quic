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
  {s with regs := {s.regs with rbp := (s.mem.readSize .q (s.regs.rsi+8))},rip := s.rip+4}

theorem at_inst23 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩] s (inst23 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst23
  all_goals try rfl

def inst27 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdx},rip := s.rip+3}

theorem at_inst27 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 27) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩] s (inst27 s) := by
  apply wrapperAt e.geometry (size os _) 27 ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst27
  all_goals try rfl

def inst30 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := (s.mem.readSize .q (s.regs.rsi+16))},rip := s.rip+4}

theorem at_inst30 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 30) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩] s (inst30 s) := by
  apply wrapperAt e.geometry (size os _) 30 ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst30
  all_goals try rfl

def inst34 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rsi+24))},rip := s.rip+4}

theorem at_inst34 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 34) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩] s (inst34 s) := by
  apply wrapperAt e.geometry (size os _) 34 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst34
  all_goals try rfl

def inst38 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rcx,rip := s.rip+4}

theorem at_inst38 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 38) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx), 4⟩] s (inst38 s) := by
  apply wrapperAt e.geometry (size os _) 38 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst38
  all_goals try rfl

def inst42 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) 0,rip := s.rip+9}

theorem at_inst42 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 42) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩] s (inst42 s) := by
  apply wrapperAt e.geometry (size os _) 42 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst42
  all_goals try rfl

def inst51 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r13 s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst51 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 51) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩] s (inst51 s) := by
  apply wrapperAt e.geometry (size os _) 51 ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst51
  all_goals try rfl

def inst54 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+867) else {s with rip := s.rip+6}

theorem at_inst54 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 54) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 867, 6⟩] s (inst54 s) := by
  apply wrapperAt e.geometry (size os _) 54 ⟨.jcc .e 867, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst54
  all_goals try rfl

def inst60 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+72))},rip := s.rip+4}

theorem at_inst60 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 60) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩] s (inst60 s) := by
  apply wrapperAt e.geometry (size os _) 60 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst60
  all_goals try rfl

def inst64 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (Value.trunc .d (Value.trunc .d s.regs.rax &&& 262144))},flags := Flags.logic .d (Value.trunc .d s.regs.rax &&& 262144) s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst64 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 64) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rax) (.imm 262144), 5⟩] s (inst64 s) := by
  apply wrapperAt e.geometry (size os _) 64 ⟨.bin .and .d (.reg .rax) (.imm 262144), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst64
  all_goals try rfl

def inst69 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax,rip := s.rip+5}

theorem at_inst69 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 69) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩] s (inst69 s) := by
  apply wrapperAt e.geometry (size os _) 69 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst69
  all_goals try rfl

def inst74 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem at_inst74 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 74) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (inst74 s) := by
  apply wrapperAt e.geometry (size os _) 74 ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst74
  all_goals try rfl

def inst77 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rsi,rip := s.rip+5}

theorem at_inst77 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 77) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩] s (inst77 s) := by
  apply wrapperAt e.geometry (size os _) 77 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst77
  all_goals try rfl

def inst82 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rsp+96)},rip := s.rip+5}

theorem at_inst82 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 82) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩] s (inst82 s) := by
  apply wrapperAt e.geometry (size os _) 82 ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst82
  all_goals try rfl

def inst87 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+104)},rip := s.rip+5}

theorem at_inst87 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 87) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩] s (inst87 s) := by
  apply wrapperAt e.geometry (size os _) 87 ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst87
  all_goals try rfl

end Quic.OnAck.X86_64
