import Proofs.QuicStreamTellX86RoomExecute
import Proofs.QuicStreamTellNotice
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

def inst73 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst73 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 73) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst73 s) := by
  apply wrapperAt e.geometry (size os _) 73 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst73
  all_goals try rfl

def inst76 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 76) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) 76 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst76
  all_goals try rfl

def inst81 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst81 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 81) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst81 s) := by
  apply wrapperAt e.geometry (size os _) 81 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst81
  all_goals try rfl

def inst257 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst257 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 257) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst257 s) := by
  apply wrapperAt e.geometry (size os _) 257 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst257
  all_goals try rfl

def inst260 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 260) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) 260 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst260
  all_goals try rfl

def inst265 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst265 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 265) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst265 s) := by
  apply wrapperAt e.geometry (size os _) 265 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst265
  all_goals try rfl

def inst557 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst557 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 557) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst557 s) := by
  apply wrapperAt e.geometry (size os _) 557 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst557
  all_goals try rfl

def inst560 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 560) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) 560 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst560
  all_goals try rfl

def inst565 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst565 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 565) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst565 s) := by
  apply wrapperAt e.geometry (size os _) 565 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst565
  all_goals try rfl

def inst682 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst682 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 682) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst682 s) := by
  apply wrapperAt e.geometry (size os _) 682 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst682
  all_goals try rfl

def inst685 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst685 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 685) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst685 s) := by
  apply wrapperAt e.geometry (size os _) 685 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst685
  all_goals try rfl

def inst690 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst690 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 690) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst690 s) := by
  apply wrapperAt e.geometry (size os _) 690 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst690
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
  {s with regs := {s.regs with rsi := s.regs.rsp+24},rip := s.rip+5}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 836) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) 836 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst836
  all_goals try rfl

def inst841 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst841 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 841) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst841 s) := by
  apply wrapperAt e.geometry (size os _) 841 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst841
  all_goals try rfl

end Quic.StreamTell.X86_64
