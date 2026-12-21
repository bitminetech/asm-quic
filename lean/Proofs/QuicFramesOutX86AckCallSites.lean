import Proofs.QuicFramesOutAckResult
import Proofs.QuicFramesOutAckLink
import Proofs.QuicFramesOutX86ThroughPending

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

def inst183 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r13 - 1184},rip := s.rip+7}

theorem at_inst183 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 183) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r13, disp := -1184}, 7⟩] s (inst183 s) := by
  apply wrapperAt e.geometry (size os _) 183 ⟨.lea .q .rdx {base := some .r13, disp := -1184}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst183
  rw [BitVec.sub_eq_add_neg]
  rfl

def inst190 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12},rip := s.rip+3}

theorem at_inst190 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 190) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩] s (inst190 s) := by
  apply wrapperAt e.geometry (size os _) 190 ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst190
  all_goals try rfl

def inst193 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax - s.regs.rdx},flags := Flags.sub .q s.regs.rax s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst193 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 193) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩] s (inst193 s) := by
  apply wrapperAt e.geometry (size os _) 193 ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst193
  all_goals try rfl

def inst196 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax,rip := s.rip+5}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 196) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) 196 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst196
  all_goals try rfl

def inst201 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+208)},rip := s.rip+7}

theorem at_inst201 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 201) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 208}), 7⟩] s (inst201 s) := by
  apply wrapperAt e.geometry (size os _) 201 ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 208}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst201
  all_goals try rfl

def inst208 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax,rip := s.rip+5}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 208) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) 208 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst208
  all_goals try rfl

def inst213 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rbp,rip := s.rip+5}

theorem at_inst213 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 213) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩] s (inst213 s) := by
  apply wrapperAt e.geometry (size os _) 213 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst213
  all_goals try rfl

def inst218 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst218 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 218) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst218 s) := by
  apply wrapperAt e.geometry (size os _) 218 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst218
  all_goals try rfl

def inst221 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst221 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 221) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst221 s) := by
  apply wrapperAt e.geometry (size os _) 221 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst221
  all_goals try rfl

def inst226 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst226 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 226) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 56}, 5⟩] s (inst226 s) := by
  apply wrapperAt e.geometry (size os _) 226 ⟨.lea .q .rcx {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst226
  all_goals try rfl

end Quic.FramesOut.X86_64
