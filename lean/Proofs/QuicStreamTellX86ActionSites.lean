import Proofs.QuicStreamTellX86ActionBack

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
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

def inst106 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 6},rip := s.rip+5}

theorem at_inst106 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 106) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩] s (inst106 s) := by
  apply wrapperAt e.geometry (size os _) 106 ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst106
  all_goals try rfl

def inst111 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 40},rip := s.rip+5}

theorem at_inst111 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 111) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 40), 5⟩] s (inst111 s) := by
  apply wrapperAt e.geometry (size os _) 111 ⟨.mov .d (.reg .rsi) (.imm 40), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst111
  all_goals try rfl

def inst116 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 116) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) 116 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst116
  all_goals try rfl

def inst121 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst121 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 121) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst121 s) := by
  apply wrapperAt e.geometry (size os _) 121 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst121
  all_goals try rfl

def inst126 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst126 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 126) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst126 s) := by
  apply wrapperAt e.geometry (size os _) 126 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst126
  all_goals try rfl

def inst129 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst129 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 129) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst129 s) := by
  apply wrapperAt e.geometry (size os _) 129 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst129
  all_goals try rfl

def inst134 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst134 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 134) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst134 s) := by
  apply wrapperAt e.geometry (size os _) 134 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst134
  all_goals try rfl

def inst323 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 7},rip := s.rip+5}

theorem at_inst323 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 323) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 7), 5⟩] s (inst323 s) := by
  apply wrapperAt e.geometry (size os _) 323 ⟨.mov .d (.reg .rdi) (.imm 7), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst323
  all_goals try rfl

def inst328 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 328) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) 328 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst328
  all_goals try rfl

def inst333 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst333 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 333) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst333 s) := by
  apply wrapperAt e.geometry (size os _) 333 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst333
  all_goals try rfl

def inst338 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst338 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 338) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst338 s) := by
  apply wrapperAt e.geometry (size os _) 338 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst338
  all_goals try rfl

def inst341 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst341 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 341) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst341 s) := by
  apply wrapperAt e.geometry (size os _) 341 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst341
  all_goals try rfl

def inst346 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst346 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 346) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst346 s) := by
  apply wrapperAt e.geometry (size os _) 346 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst346
  all_goals try rfl

def inst590 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 8},rip := s.rip+5}

theorem at_inst590 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 590) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 8), 5⟩] s (inst590 s) := by
  apply wrapperAt e.geometry (size os _) 590 ⟨.mov .d (.reg .rdi) (.imm 8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst590
  all_goals try rfl

def inst595 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 24},rip := s.rip+5}

theorem at_inst595 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 595) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 24), 5⟩] s (inst595 s) := by
  apply wrapperAt e.geometry (size os _) 595 ⟨.mov .d (.reg .rsi) (.imm 24), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst595
  all_goals try rfl

def inst600 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 600) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) 600 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst600
  all_goals try rfl

def inst605 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst605 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 605) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst605 s) := by
  apply wrapperAt e.geometry (size os _) 605 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst605
  all_goals try rfl

def inst610 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst610 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 610) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst610 s) := by
  apply wrapperAt e.geometry (size os _) 610 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst610
  all_goals try rfl

def inst613 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst613 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 613) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst613 s) := by
  apply wrapperAt e.geometry (size os _) 613 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst613
  all_goals try rfl

def inst618 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst618 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 618) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst618 s) := by
  apply wrapperAt e.geometry (size os _) 618 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst618
  all_goals try rfl

def inst715 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 9},rip := s.rip+5}

theorem at_inst715 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 715) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 9), 5⟩] s (inst715 s) := by
  apply wrapperAt e.geometry (size os _) 715 ⟨.mov .d (.reg .rdi) (.imm 9), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst715
  all_goals try rfl

def inst720 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 32},rip := s.rip+5}

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 720) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) 720 ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst720
  all_goals try rfl

def inst725 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst725 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 725) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst725 s) := by
  apply wrapperAt e.geometry (size os _) 725 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst725
  all_goals try rfl

def inst730 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst730 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 730) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst730 s) := by
  apply wrapperAt e.geometry (size os _) 730 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst730
  all_goals try rfl

def inst735 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst735 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 735) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst735 s) := by
  apply wrapperAt e.geometry (size os _) 735 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst735
  all_goals try rfl

def inst738 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst738 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 738) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst738 s) := by
  apply wrapperAt e.geometry (size os _) 738 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst738
  all_goals try rfl

def inst743 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst743 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 743) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst743 s) := by
  apply wrapperAt e.geometry (size os _) 743 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst743
  all_goals try rfl

def inst866 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 10},rip := s.rip+5}

theorem at_inst866 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 866) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 10), 5⟩] s (inst866 s) := by
  apply wrapperAt e.geometry (size os _) 866 ⟨.mov .d (.reg .rdi) (.imm 10), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst866
  all_goals try rfl

def inst871 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 32},rip := s.rip+5}

theorem at_inst871 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 871) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩] s (inst871 s) := by
  apply wrapperAt e.geometry (size os _) 871 ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst871
  all_goals try rfl

def inst876 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst876 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 876) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst876 s) := by
  apply wrapperAt e.geometry (size os _) 876 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst876
  all_goals try rfl

def inst881 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst881 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 881) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst881 s) := by
  apply wrapperAt e.geometry (size os _) 881 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst881
  all_goals try rfl

def inst886 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst886 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 886) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst886 s) := by
  apply wrapperAt e.geometry (size os _) 886 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst886
  all_goals try rfl

def inst889 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst889 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 889) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst889 s) := by
  apply wrapperAt e.geometry (size os _) 889 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst889
  all_goals try rfl

def inst894 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst894 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 894) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst894 s) := by
  apply wrapperAt e.geometry (size os _) 894 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst894
  all_goals try rfl

end Quic.StreamTell.X86_64
