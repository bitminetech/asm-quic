import Proofs.QuicAppFramesX86PutReturn

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst380 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+224)},rip := s.rip+7}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 380) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 224}), 7⟩] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) 380 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 224}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst380
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst387 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst387 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 387) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst387 s) := by
  apply wrapperAt e.geometry (size os _) 387 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst387
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst391 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst391 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 391) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst391 s) := by
  apply wrapperAt e.geometry (size os _) 391 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst391
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst394 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst394 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 394) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst394 s) := by
  apply wrapperAt e.geometry (size os _) 394 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst394
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst399 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst399 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 399) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst399 s) := by
  apply wrapperAt e.geometry (size os _) 399 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst399
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst569 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2128)},rip := s.rip+7}

theorem at_inst569 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 569) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2128}), 7⟩] s (inst569 s) := by
  apply wrapperAt e.geometry (size os _) 569 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2128}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst569
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst576 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 576) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) 576 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst576
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst580 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 580) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) 580 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst580
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst583 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst583 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 583) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst583 s) := by
  apply wrapperAt e.geometry (size os _) 583 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst583
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst588 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 588) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) 588 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst588
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst754 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2168)},rip := s.rip+7}

theorem at_inst754 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 754) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2168}), 7⟩] s (inst754 s) := by
  apply wrapperAt e.geometry (size os _) 754 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2168}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst754
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst761 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst761 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 761) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst761 s) := by
  apply wrapperAt e.geometry (size os _) 761 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst761
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst765 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst765 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 765) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst765 s) := by
  apply wrapperAt e.geometry (size os _) 765 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst765
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst768 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 768) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) 768 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst768
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst773 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst773 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 773) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst773 s) := by
  apply wrapperAt e.geometry (size os _) 773 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst773
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.X86_64
