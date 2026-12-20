import Proofs.QuicStreamFrameX86Move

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

def inst35 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) 1,rip := s.rip+9}

theorem at_inst35 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 35) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 1), 9⟩] s (inst35 s) := by
  apply wrapperAt e.geometry (size os _) 35 ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst35
  all_goals try rfl

def inst44 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.r13+32)},rip := s.rip+4}

theorem at_inst44 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 44) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .r13, disp := 32}), 4⟩] s (inst44 s) := by
  apply wrapperAt e.geometry (size os _) 44 ⟨.mov .q (.reg .rdi) (.mem {base := some .r13, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst44
  all_goals try rfl

def inst48 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+s.regs.r15},flags := Flags.add .q s.regs.rdi s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst48 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 48) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩] s (inst48 s) := by
  apply wrapperAt e.geometry (size os _) 48 ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst48
  all_goals try rfl

def inst51 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx+40},rip := s.rip+4}

theorem at_inst51 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 51) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 40}, 4⟩] s (inst51 s) := by
  apply wrapperAt e.geometry (size os _) 51 ⟨.lea .q .rsi {base := some .rbx, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst51
  all_goals try rfl

def inst55 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r13+40},rip := s.rip+4}

theorem at_inst55 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 55) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .r13, disp := 40}, 4⟩] s (inst55 s) := by
  apply wrapperAt e.geometry (size os _) 55 ⟨.lea .q .rdx {base := some .r13, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst55
  all_goals try rfl

def inst59 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst59 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 59) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 112}, 5⟩] s (inst59 s) := by
  apply wrapperAt e.geometry (size os _) 59 ⟨.lea .q .rcx {base := some .rsp, disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst59
  all_goals try rfl

def inst64 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+120},rip := s.rip+5}

theorem at_inst64 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 64) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 120}, 5⟩] s (inst64 s) := by
  apply wrapperAt e.geometry (size os _) 64 ⟨.lea .q .r8 {base := some .rsp, disp := 120}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst64
  all_goals try rfl

end Quic.StreamFrame.X86_64
