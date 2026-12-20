import Proofs.QuicStreamOutX86GateLaunch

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

def inst148 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 1,rip := s.rip+9}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 148) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) 148 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst148
  all_goals try rfl

def inst157 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst157 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 157) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst157 s) := by
  apply wrapperAt e.geometry (size os _) 157 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst157
  all_goals try rfl

def inst160 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 160) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) 160 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst160
  all_goals try rfl

def inst164 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 164) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) 164 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst164
  all_goals try rfl

def inst169 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst169 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 169) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst169 s) := by
  apply wrapperAt e.geometry (size os _) 169 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst169
  all_goals try rfl

def inst174 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst174 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 174) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst174 s) := by
  apply wrapperAt e.geometry (size os _) 174 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst174
  all_goals try rfl

def inst434 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 1,rip := s.rip+9}

theorem at_inst434 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 434) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩] s (inst434 s) := by
  apply wrapperAt e.geometry (size os _) 434 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst434
  all_goals try rfl

def inst443 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst443 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 443) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst443 s) := by
  apply wrapperAt e.geometry (size os _) 443 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst443
  all_goals try rfl

def inst446 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst446 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 446) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst446 s) := by
  apply wrapperAt e.geometry (size os _) 446 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst446
  all_goals try rfl

def inst450 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst450 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 450) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst450 s) := by
  apply wrapperAt e.geometry (size os _) 450 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst450
  all_goals try rfl

def inst455 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst455 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 455) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst455 s) := by
  apply wrapperAt e.geometry (size os _) 455 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst455
  all_goals try rfl

def inst460 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 460) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) 460 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst460
  all_goals try rfl

def inst684 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 1,rip := s.rip+9}

theorem at_inst684 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 684) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩] s (inst684 s) := by
  apply wrapperAt e.geometry (size os _) 684 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst684
  all_goals try rfl

def inst693 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst693 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 693) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst693 s) := by
  apply wrapperAt e.geometry (size os _) 693 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst693
  all_goals try rfl

def inst696 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r14+40},rip := s.rip+4}

theorem at_inst696 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 696) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩] s (inst696 s) := by
  apply wrapperAt e.geometry (size os _) 696 ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst696
  all_goals try rfl

def inst700 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 700) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) 700 ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst700
  all_goals try rfl

def inst705 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst705 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 705) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩] s (inst705 s) := by
  apply wrapperAt e.geometry (size os _) 705 ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst705
  all_goals try rfl

def inst710 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst710 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 710) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩] s (inst710 s) := by
  apply wrapperAt e.geometry (size os _) 710 ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst710
  all_goals try rfl

end Quic.StreamOut.X86_64
