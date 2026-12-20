import Proofs.QuicV3X86_64Width
import Proofs.QuicStreamFrameStaging
import Proofs.QuicStreamFrameX86Finish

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

def inst398 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+64) 2,rip := s.rip+5}

theorem at_inst398 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 398) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 64}) (.imm 2), 5⟩] s (inst398 s) := by
  apply wrapperAt e.geometry (size os _) 398 ⟨.mov .b (.mem {base := some .rsp, disp := 64}) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst398
  all_goals try rfl

def inst403 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rsp+56))},rip := s.rip+4}

theorem at_inst403 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 403) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 56}), 4⟩] s (inst403 s) := by
  apply wrapperAt e.geometry (size os _) 403 ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 56}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst403
  all_goals try rfl

def inst407 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+65) (Value.trunc .b s.regs.rax),rip := s.rip+4}

theorem at_inst407 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 407) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 65}) (.reg .rax), 4⟩] s (inst407 s) := by
  apply wrapperAt e.geometry (size os _) 407 ⟨.mov .b (.mem {base := some .rsp, disp := 65}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst407
  all_goals try rfl

def inst411 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := Value.writeView .d s.regs.rdx (s.mem.readSize .d s.regs.rbp)},rip := s.rip+3}

theorem at_inst411 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 411) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdx) (.mem {base := some .rbp}), 3⟩] s (inst411 s) := by
  apply wrapperAt e.geometry (size os _) 411 ⟨.mov .d (.reg .rdx) (.mem {base := some .rbp}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst411
  all_goals try rfl

def inst414 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .w (s.regs.rsp+66) (Value.trunc .w s.regs.rdx),rip := s.rip+5}

theorem at_inst414 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 414) :
    Path engine os.profile a.b [observe s ⟨.mov .w (.mem {base := some .rsp, disp := 66}) (.reg .rdx), 5⟩] s (inst414 s) := by
  apply wrapperAt e.geometry (size os _) 414 ⟨.mov .w (.mem {base := some .rsp, disp := 66}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst414
  all_goals try rfl

def inst419 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .d s.regs.rax (s.mem.readSize .d (s.regs.r13+24))},rip := s.rip+4}

theorem at_inst419 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 419) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.mem {base := some .r13, disp := 24}), 4⟩] s (inst419 s) := by
  apply wrapperAt e.geometry (size os _) 419 ⟨.mov .d (.reg .rax) (.mem {base := some .r13, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst419
  all_goals try rfl

def inst423 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rsp+68) (Value.trunc .d s.regs.rax),rip := s.rip+4}

theorem at_inst423 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 423) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.mem {base := some .rsp, disp := 68}) (.reg .rax), 4⟩] s (inst423 s) := by
  apply wrapperAt e.geometry (size os _) 423 ⟨.mov .d (.mem {base := some .rsp, disp := 68}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst423
  all_goals try rfl

def inst427 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)},rip := s.rip+5}

theorem at_inst427 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 427) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (inst427 s) := by
  apply wrapperAt e.geometry (size os _) 427 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst427
  all_goals try rfl

def inst432 (s : Cpu) : Cpu :=
  Quic.V3.X86_64.shifted s .shl .q .rax 48 4

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 432) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .rax) (.imm8 48), 4⟩] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) 432 ⟨.shift .shl .q (.reg .rax) (.imm8 48), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  exact Quic.V3.X86_64.shiftStep s live .shl .q .rax (.imm8 48) 4

def inst436 (s : Cpu) : Cpu :=
  let v := s.regs.rax ||| s.mem.readSize .q s.regs.r13
  {s.undefBit.2 with regs := {s.regs with rax := v},flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 436) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.reg .rax) (.mem {base := some .r13}), 4⟩] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) 436 ⟨.bin .or .q (.reg .rax) (.mem {base := some .r13}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst436
  all_goals try rfl

def inst440 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rax,rip := s.rip+5}

theorem at_inst440 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 440) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩] s (inst440 s) := by
  apply wrapperAt e.geometry (size os _) 440 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst440
  all_goals try rfl

def inst445 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst445 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 445) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst445 s) := by
  apply wrapperAt e.geometry (size os _) 445 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst445
  all_goals try rfl

def inst448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 448) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) 448 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst448
  all_goals try rfl

def inst458 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx+40},rip := s.rip+4}

theorem at_inst458 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 458) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 40}, 4⟩] s (inst458 s) := by
  apply wrapperAt e.geometry (size os _) 458 ⟨.lea .q .rdi {base := some .rbx, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst458
  all_goals try rfl

def inst467 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)},rip := s.rip+5}

theorem at_inst467 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 467) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (inst467 s) := by
  apply wrapperAt e.geometry (size os _) 467 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst467
  all_goals try rfl

def inst472 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+120)},rip := s.rip+5}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 472) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 120}), 5⟩] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) 472 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 120}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst472
  all_goals try rfl

end Quic.StreamFrame.X86_64
