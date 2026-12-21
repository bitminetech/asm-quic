import Proofs.QuicStreamTellX86ReleaseRun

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

def inst1097 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp-s.regs.r15},flags := Flags.sub .q s.regs.rbp s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst1097 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1097) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rbp) (.reg .r15), 3⟩] s (inst1097 s) := by
  apply wrapperAt e.geometry (size os _) 1097 ⟨.bin .sub .q (.reg .rbp) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1097
  all_goals try rfl

def inst1100 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rbp,rip := s.rip+5}

theorem at_inst1100 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1100) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rbp), 5⟩] s (inst1100 s) := by
  apply wrapperAt e.geometry (size os _) 1100 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rbp), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1100
  all_goals try rfl

def inst1105 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst1105 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1105) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst1105 s) := by
  apply wrapperAt e.geometry (size os _) 1105 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1105
  all_goals try rfl

def inst1110 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst1110 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1110) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst1110 s) := by
  apply wrapperAt e.geometry (size os _) 1110 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1110
  all_goals try rfl

def inst1118 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1},rip := s.rip+5}

theorem at_inst1118 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1118) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 1), 5⟩] s (inst1118 s) := by
  apply wrapperAt e.geometry (size os _) 1118 ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1118
  all_goals try rfl

def inst1123 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+2)

theorem at_inst1123 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1123) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 2), 2⟩] s (inst1123 s) := by
  apply wrapperAt e.geometry (size os _) 1123 ⟨.jmp (.rel 2), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1123
  all_goals try rfl

end Quic.StreamTell.X86_64
