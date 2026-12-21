import Proofs.QuicFramesOutPendingOwner
import Proofs.QuicFramesOutPendingKey
import Proofs.QuicFramesOutX86AckCost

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

def inst128 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx},rip := s.rip+3}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 128) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) 128 ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst128
  all_goals try rfl

def inst131 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi - s.regs.r15},flags := Flags.sub .q s.regs.rsi s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst131 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 131) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rsi) (.reg .r15), 3⟩] s (inst131 s) := by
  apply wrapperAt e.geometry (size os _) 131 ⟨.bin .sub .q (.reg .rsi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst131
  all_goals try rfl

def inst134 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rsi,rip := s.rip+5}

theorem at_inst134 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 134) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (inst134 s) := by
  apply wrapperAt e.geometry (size os _) 134 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst134
  all_goals try rfl

def inst139 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 0,rip := s.rip+9}

theorem at_inst139 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 139) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩] s (inst139 s) := by
  apply wrapperAt e.geometry (size os _) 139 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst139
  all_goals try rfl

def inst148 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 148) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) 148 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst148
  all_goals try rfl

def inst151 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst151 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 151) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst151 s) := by
  apply wrapperAt e.geometry (size os _) 151 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst151
  all_goals try rfl

def inst156 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 156) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) 156 ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst156
  all_goals try rfl

def inst161 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst161 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 161) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst161 s) := by
  apply wrapperAt e.geometry (size os _) 161 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst161
  all_goals try rfl

def inst171 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+48)) 0 s.flags,rip := s.rip+6}

theorem at_inst171 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 171) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 6⟩] s (inst171 s) := by
  apply wrapperAt e.geometry (size os _) 171 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst171
  all_goals try rfl

def inst177 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+425) else {s with rip := s.rip+6}

theorem at_inst177 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 177) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 425, 6⟩] s (inst177 s) := by
  apply wrapperAt e.geometry (size os _) 177 ⟨.jcc .e 425, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst177
  all_goals try rfl

end Quic.FramesOut.X86_64
