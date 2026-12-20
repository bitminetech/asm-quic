import Proofs.QuicAppFramesX86RecordLive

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

def inst142 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 6,rip := s.rip+9}

theorem at_inst142 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 142) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 6), 9⟩] s (inst142 s) := by
  apply wrapperAt e.geometry (size os _) 142 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 6), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst142
  all_goals try rfl

def inst151 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 0,rip := s.rip+9}

theorem at_inst151 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 151) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩] s (inst151 s) := by
  apply wrapperAt e.geometry (size os _) 151 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst151
  all_goals try rfl

def inst160 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 160) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) 160 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst160
  all_goals try rfl

def inst163 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst163 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 163) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst163 s) := by
  apply wrapperAt e.geometry (size os _) 163 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst163
  all_goals try rfl

def inst444 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 444) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) 444 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst444
  all_goals try rfl

def inst449 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 9,rip := s.rip+9}

theorem at_inst449 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 449) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 9), 9⟩] s (inst449 s) := by
  apply wrapperAt e.geometry (size os _) 449 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 9), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst449
  all_goals try rfl

def inst458 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rcx,rip := s.rip+5}

theorem at_inst458 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 458) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩] s (inst458 s) := by
  apply wrapperAt e.geometry (size os _) 458 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst458
  all_goals try rfl

def inst463 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst463 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 463) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst463 s) := by
  apply wrapperAt e.geometry (size os _) 463 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst463
  all_goals try rfl

def inst466 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst466 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 466) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst466 s) := by
  apply wrapperAt e.geometry (size os _) 466 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst466
  all_goals try rfl

def inst630 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 3,rip := s.rip+9}

theorem at_inst630 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 630) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 3), 9⟩] s (inst630 s) := by
  apply wrapperAt e.geometry (size os _) 630 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 3), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst630
  all_goals try rfl

def inst639 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 0,rip := s.rip+9}

theorem at_inst639 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 639) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩] s (inst639 s) := by
  apply wrapperAt e.geometry (size os _) 639 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst639
  all_goals try rfl

def inst648 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 648) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) 648 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst648
  all_goals try rfl

def inst651 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst651 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 651) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst651 s) := by
  apply wrapperAt e.geometry (size os _) 651 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst651
  all_goals try rfl

def inst815 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 5,rip := s.rip+9}

theorem at_inst815 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 815) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 5), 9⟩] s (inst815 s) := by
  apply wrapperAt e.geometry (size os _) 815 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 5), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst815
  all_goals try rfl

def inst824 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 0,rip := s.rip+9}

theorem at_inst824 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 824) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩] s (inst824 s) := by
  apply wrapperAt e.geometry (size os _) 824 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst824
  all_goals try rfl

def inst833 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst833 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 833) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst833 s) := by
  apply wrapperAt e.geometry (size os _) 833 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst833
  all_goals try rfl

def inst836 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 836) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) 836 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst836
  all_goals try rfl

end Quic.AppFrames.X86_64
