import Proofs.QuicStreamFrameX86ThroughLength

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

def inst282 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.r13},rip := s.rip+4}

theorem at_inst282 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 282) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r13}), 4⟩] s (inst282 s) := by
  apply wrapperAt e.geometry (size os _) 282 ⟨.mov .q (.reg .rax) (.mem {base := some .r13}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst282
  all_goals try rfl

def inst286 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rax,rip := s.rip+5}

theorem at_inst286 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 286) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩] s (inst286 s) := by
  apply wrapperAt e.geometry (size os _) 286 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst286
  all_goals try rfl

def inst291 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)},rip := s.rip+5}

theorem at_inst291 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 291) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (inst291 s) := by
  apply wrapperAt e.geometry (size os _) 291 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst291
  all_goals try rfl

def inst296 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) s.regs.rax,rip := s.rip+5}

theorem at_inst296 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 296) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩] s (inst296 s) := by
  apply wrapperAt e.geometry (size os _) 296 ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst296
  all_goals try rfl

def inst301 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.r15},rip := s.rip+3}

theorem at_inst301 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 301) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r15}), 3⟩] s (inst301 s) := by
  apply wrapperAt e.geometry (size os _) 301 ⟨.mov .q (.reg .rax) (.mem {base := some .r15}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst301
  all_goals try rfl

def inst304 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rax,rip := s.rip+5}

theorem at_inst304 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 304) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rax), 5⟩] s (inst304 s) := by
  apply wrapperAt e.geometry (size os _) 304 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst304
  all_goals try rfl

def inst309 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp},rip := s.rip+3}

theorem at_inst309 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 309) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (inst309 s) := by
  apply wrapperAt e.geometry (size os _) 309 ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst309
  all_goals try rfl

def inst312 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r15},rip := s.rip+3}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 312) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) 312 ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst312
  all_goals try rfl

def inst315 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst315 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 315) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst315 s) := by
  apply wrapperAt e.geometry (size os _) 315 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst315
  all_goals try rfl

def inst320 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+96},rip := s.rip+5}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 320) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 96}, 5⟩] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) 320 ⟨.lea .q .rcx {base := some .rsp, disp := 96}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst320
  all_goals try rfl

def inst325 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r12},rip := s.rip+3}

theorem at_inst325 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 325) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .r12), 3⟩] s (inst325 s) := by
  apply wrapperAt e.geometry (size os _) 325 ⟨.mov .q (.reg .r8) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst325
  all_goals try rfl

end Quic.StreamFrame.X86_64
