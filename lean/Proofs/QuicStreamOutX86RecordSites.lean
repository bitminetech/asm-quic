import Proofs.QuicStreamOutX86Clear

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

def inst364 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 7,rip := s.rip+9}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 364) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 7), 9⟩] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) 364 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 7), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst364
  all_goals try rfl

def inst373 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst373 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 373) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩] s (inst373 s) := by
  apply wrapperAt e.geometry (size os _) 373 ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst373
  all_goals try rfl

def inst378 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+4}

theorem at_inst378 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 378) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbp}, 4⟩] s (inst378 s) := by
  apply wrapperAt e.geometry (size os _) 378 ⟨.lea .q .rsi {base := some .rbp}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst378
  all_goals try rfl

def inst382 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+88},rip := s.rip+5}

theorem at_inst382 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 382) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩] s (inst382 s) := by
  apply wrapperAt e.geometry (size os _) 382 ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst382
  all_goals try rfl

def inst387 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r14},rip := s.rip+3}

theorem at_inst387 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 387) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩] s (inst387 s) := by
  apply wrapperAt e.geometry (size os _) 387 ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst387
  all_goals try rfl

def inst600 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 8,rip := s.rip+9}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 600) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 8), 9⟩] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) 600 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 8), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst600
  all_goals try rfl

def inst609 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst609 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 609) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩] s (inst609 s) := by
  apply wrapperAt e.geometry (size os _) 609 ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst609
  all_goals try rfl

def inst614 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+4}

theorem at_inst614 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 614) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbp}, 4⟩] s (inst614 s) := by
  apply wrapperAt e.geometry (size os _) 614 ⟨.lea .q .rsi {base := some .rbp}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst614
  all_goals try rfl

def inst618 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+88},rip := s.rip+5}

theorem at_inst618 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 618) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩] s (inst618 s) := by
  apply wrapperAt e.geometry (size os _) 618 ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst618
  all_goals try rfl

def inst623 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r14},rip := s.rip+3}

theorem at_inst623 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 623) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩] s (inst623 s) := by
  apply wrapperAt e.geometry (size os _) 623 ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst623
  all_goals try rfl

def inst845 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 4,rip := s.rip+9}

theorem at_inst845 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 845) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 4), 9⟩] s (inst845 s) := by
  apply wrapperAt e.geometry (size os _) 845 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 4), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst845
  all_goals try rfl

def inst854 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst854 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 854) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩] s (inst854 s) := by
  apply wrapperAt e.geometry (size os _) 854 ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst854
  all_goals try rfl

def inst859 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+4}

theorem at_inst859 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 859) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbp}, 4⟩] s (inst859 s) := by
  apply wrapperAt e.geometry (size os _) 859 ⟨.lea .q .rsi {base := some .rbp}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst859
  all_goals try rfl

def inst863 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+88},rip := s.rip+5}

theorem at_inst863 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 863) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩] s (inst863 s) := by
  apply wrapperAt e.geometry (size os _) 863 ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst863
  all_goals try rfl

def inst868 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r14},rip := s.rip+3}

theorem at_inst868 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 868) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩] s (inst868 s) := by
  apply wrapperAt e.geometry (size os _) 868 ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst868
  all_goals try rfl

end Quic.StreamOut.X86_64
