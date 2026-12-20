import Proofs.QuicStreamFrameX86PutReturn

namespace Quic.StreamFrame.X86_64

open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst116 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp 8,rip := s.rip+8}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 116) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.imm 8), 8⟩] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) 116 ⟨.mov .q (.mem {base := some .rsp}) (.imm 8), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst116
  all_goals try rfl

def inst124 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+32},rip := s.rip+4}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 124) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbp, disp := 32}, 4⟩] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) 124 ⟨.lea .q .rdi {base := some .rbp, disp := 32}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst124
  all_goals try rfl

def inst128 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp},rip := s.rip+3}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 128) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) 128 ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst128
  all_goals try rfl

def inst131 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst131 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 131) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩] s (inst131 s) := by
  apply wrapperAt e.geometry (size os _) 131 ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst131
  all_goals try rfl

def inst141 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst141 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 141) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst141 s) := by
  apply wrapperAt e.geometry (size os _) 141 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst141
  all_goals try rfl

def inst143 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+352) else {s with rip := s.rip+6}

theorem at_inst143 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 143) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 352, 6⟩] s (inst143 s) := by
  apply wrapperAt e.geometry (size os _) 143 ⟨.jcc .ne 352, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst143
  all_goals try rfl

def inst149 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r13},rip := s.rip+3}

theorem at_inst149 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 149) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩] s (inst149 s) := by
  apply wrapperAt e.geometry (size os _) 149 ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst149
  all_goals try rfl

def inst152 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp},rip := s.rip+3}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 152) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) 152 ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst152
  all_goals try rfl

def inst155 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst155 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 155) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩] s (inst155 s) := by
  apply wrapperAt e.geometry (size os _) 155 ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst155
  all_goals try rfl

def inst165 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst165 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 165) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst165 s) := by
  apply wrapperAt e.geometry (size os _) 165 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst165
  all_goals try rfl

def inst167 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+328) else {s with rip := s.rip+6}

theorem at_inst167 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 167) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 328, 6⟩] s (inst167 s) := by
  apply wrapperAt e.geometry (size os _) 167 ⟨.jcc .ne 328, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst167
  all_goals try rfl

end Quic.StreamFrame.X86_64
