import Proofs.QuicStreamTellX86ConnExecute
import Proofs.QuicStreamTellHandles
import Proofs.QuicStreamTellX86Launch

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

def inst164 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 164) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) 164 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst164
  all_goals try rfl

def inst167 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem at_inst167 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 167) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (inst167 s) := by
  apply wrapperAt e.geometry (size os _) 167 ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst167
  all_goals try rfl

def inst170 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12+16},rip := s.rip+5}

theorem at_inst170 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 170) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩] s (inst170 s) := by
  apply wrapperAt e.geometry (size os _) 170 ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst170
  all_goals try rfl

def inst180 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 180) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) 180 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst180
  all_goals try rfl

def inst183 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx},rip := s.rip+3}

theorem at_inst183 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 183) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩] s (inst183 s) := by
  apply wrapperAt e.geometry (size os _) 183 ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst183
  all_goals try rfl

def inst186 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12+24},rip := s.rip+5}

theorem at_inst186 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 186) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r12, disp := 24}, 5⟩] s (inst186 s) := by
  apply wrapperAt e.geometry (size os _) 186 ⟨.lea .q .rdx {base := some .r12, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst186
  all_goals try rfl

def inst378 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst378 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 378) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst378 s) := by
  apply wrapperAt e.geometry (size os _) 378 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst378
  all_goals try rfl

def inst381 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem at_inst381 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 381) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (inst381 s) := by
  apply wrapperAt e.geometry (size os _) 381 ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst381
  all_goals try rfl

def inst384 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rax+16},rip := s.rip+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 384) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rax, disp := 16}, 4⟩] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) 384 ⟨.lea .q .rdx {base := some .rax, disp := 16}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst384
  all_goals try rfl

def inst648 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 648) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) 648 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst648
  all_goals try rfl

def inst651 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem at_inst651 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 651) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (inst651 s) := by
  apply wrapperAt e.geometry (size os _) 651 ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst651
  all_goals try rfl

def inst654 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12+16},rip := s.rip+5}

theorem at_inst654 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 654) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩] s (inst654 s) := by
  apply wrapperAt e.geometry (size os _) 654 ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst654
  all_goals try rfl

def inst773 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst773 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 773) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst773 s) := by
  apply wrapperAt e.geometry (size os _) 773 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst773
  all_goals try rfl

def inst776 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem at_inst776 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 776) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (inst776 s) := by
  apply wrapperAt e.geometry (size os _) 776 ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst776
  all_goals try rfl

def inst779 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12+16},rip := s.rip+5}

theorem at_inst779 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 779) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩] s (inst779 s) := by
  apply wrapperAt e.geometry (size os _) 779 ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst779
  all_goals try rfl

def inst924 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst924 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 924) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst924 s) := by
  apply wrapperAt e.geometry (size os _) 924 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst924
  all_goals try rfl

def inst927 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem at_inst927 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 927) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (inst927 s) := by
  apply wrapperAt e.geometry (size os _) 927 ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst927
  all_goals try rfl

def inst930 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12+16},rip := s.rip+5}

theorem at_inst930 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 930) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩] s (inst930 s) := by
  apply wrapperAt e.geometry (size os _) 930 ⟨.lea .q .rdx {base := some .r12, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst930
  all_goals try rfl

end Quic.StreamTell.X86_64
