import Proofs.QuicFramesOutX86ThroughError
import Proofs.QuicFramesOutX86Walk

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

def inst403 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst403 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 403) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst403 s) := by
  apply wrapperAt e.geometry (size os _) 403 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst403
  all_goals try rfl

def inst405 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst405 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 405) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst405 s) := by
  apply wrapperAt e.geometry (size os _) 405 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst405
  all_goals try rfl

def inst409 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+96)},rip := s.rip+5}

theorem at_inst409 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 409) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 96}), 5⟩] s (inst409 s) := by
  apply wrapperAt e.geometry (size os _) 409 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 96}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst409
  all_goals try rfl

def inst414 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+88},rip := s.rip+5}

theorem at_inst414 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 414) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩] s (inst414 s) := by
  apply wrapperAt e.geometry (size os _) 414 ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst414
  all_goals try rfl

def inst419 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst419 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 419) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst419 s) := by
  apply wrapperAt e.geometry (size os _) 419 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst419
  all_goals try rfl

def inst424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 424) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) 424 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst424
  all_goals try rfl

def inst429 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst429 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 429) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst429 s) := by
  apply wrapperAt e.geometry (size os _) 429 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst429
  all_goals try rfl

def inst788 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst788 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 788) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst788 s) := by
  apply wrapperAt e.geometry (size os _) 788 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst788
  all_goals try rfl

def inst790 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst790 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 790) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst790 s) := by
  apply wrapperAt e.geometry (size os _) 790 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst790
  all_goals try rfl

def inst794 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+96)},rip := s.rip+5}

theorem at_inst794 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 794) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 96}), 5⟩] s (inst794 s) := by
  apply wrapperAt e.geometry (size os _) 794 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 96}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst794
  all_goals try rfl

def inst799 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+88},rip := s.rip+5}

theorem at_inst799 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 799) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩] s (inst799 s) := by
  apply wrapperAt e.geometry (size os _) 799 ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst799
  all_goals try rfl

def inst804 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 804) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) 804 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst804
  all_goals try rfl

def inst809 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst809 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 809) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst809 s) := by
  apply wrapperAt e.geometry (size os _) 809 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst809
  all_goals try rfl

def inst814 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst814 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 814) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst814 s) := by
  apply wrapperAt e.geometry (size os _) 814 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst814
  all_goals try rfl

end Quic.FramesOut.X86_64
