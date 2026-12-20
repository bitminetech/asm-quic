import Proofs.QuicStreamOutX86PutReturn

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def inst206 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+32)},rip := s.rip+4}

theorem at_inst206 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 206) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 32}), 4⟩] s (inst206 s) := by
  apply wrapperAt e.geometry (size os _) 206 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst206
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst210 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst210 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 210) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst210 s) := by
  apply wrapperAt e.geometry (size os _) 210 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst210
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst214 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst214 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 214) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst214 s) := by
  apply wrapperAt e.geometry (size os _) 214 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst214
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst217 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst217 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 217) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst217 s) := by
  apply wrapperAt e.geometry (size os _) 217 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst217
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst222 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst222 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 222) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst222 s) := by
  apply wrapperAt e.geometry (size os _) 222 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst222
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst256 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+64)},rip := s.rip+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 256) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 64}), 4⟩] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) 256 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 64}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst256
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst260 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 260) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) 260 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst260
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst264 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 264) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) 264 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst264
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst267 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst267 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 267) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst267 s) := by
  apply wrapperAt e.geometry (size os _) 267 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst267
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst272 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 272) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) 272 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst272
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst306 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+104)},rip := s.rip+4}

theorem at_inst306 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 306) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 104}), 4⟩] s (inst306 s) := by
  apply wrapperAt e.geometry (size os _) 306 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 104}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst306
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst310 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst310 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 310) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst310 s) := by
  apply wrapperAt e.geometry (size os _) 310 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst310
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst314 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst314 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 314) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst314 s) := by
  apply wrapperAt e.geometry (size os _) 314 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst314
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst317 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst317 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 317) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst317 s) := by
  apply wrapperAt e.geometry (size os _) 317 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst317
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst322 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst322 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 322) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst322 s) := by
  apply wrapperAt e.geometry (size os _) 322 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst322
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst492 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+32)},rip := s.rip+4}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 492) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 32}), 4⟩] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) 492 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst492
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst496 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 496) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) 496 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst496
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 500) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) 500 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst500
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst503 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst503 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 503) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst503 s) := by
  apply wrapperAt e.geometry (size os _) 503 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst503
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst508 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst508 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 508) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst508 s) := by
  apply wrapperAt e.geometry (size os _) 508 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst508
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst542 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+64)},rip := s.rip+4}

theorem at_inst542 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 542) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 64}), 4⟩] s (inst542 s) := by
  apply wrapperAt e.geometry (size os _) 542 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 64}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst542
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst546 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst546 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 546) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst546 s) := by
  apply wrapperAt e.geometry (size os _) 546 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst546
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst550 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst550 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 550) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst550 s) := by
  apply wrapperAt e.geometry (size os _) 550 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst550
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst553 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst553 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 553) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst553 s) := by
  apply wrapperAt e.geometry (size os _) 553 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst553
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst558 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst558 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 558) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst558 s) := by
  apply wrapperAt e.geometry (size os _) 558 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst558
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst742 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+32)},rip := s.rip+4}

theorem at_inst742 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 742) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 32}), 4⟩] s (inst742 s) := by
  apply wrapperAt e.geometry (size os _) 742 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst742
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst746 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst746 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 746) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst746 s) := by
  apply wrapperAt e.geometry (size os _) 746 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst746
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst750 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst750 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 750) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst750 s) := by
  apply wrapperAt e.geometry (size os _) 750 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst750
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst753 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst753 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 753) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst753 s) := by
  apply wrapperAt e.geometry (size os _) 753 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst753
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst758 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst758 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 758) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst758 s) := by
  apply wrapperAt e.geometry (size os _) 758 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst758
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst792 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+336)},rip := s.rip+7}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 792) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 336}), 7⟩] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) 792 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 336}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst792
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst799 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rax,rip := s.rip+4}

theorem at_inst799 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 799) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst799 s) := by
  apply wrapperAt e.geometry (size os _) 799 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst799
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst803 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp},rip := s.rip+3}

theorem at_inst803 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 803) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩] s (inst803 s) := by
  apply wrapperAt e.geometry (size os _) 803 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst803
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst806 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst806 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 806) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst806 s) := by
  apply wrapperAt e.geometry (size os _) 806 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst806
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst811 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst811 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 811) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (inst811 s) := by
  apply wrapperAt e.geometry (size os _) 811 ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst811
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.StreamOut.X86_64
