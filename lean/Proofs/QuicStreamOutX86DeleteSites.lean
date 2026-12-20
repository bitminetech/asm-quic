import Proofs.QuicStreamOutRemovePost
import Proofs.QuicStreamOutX86AdvanceLoss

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

def inst974 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+128},rip := s.rip+7}

theorem at_inst974 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 974) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbp, disp := 128}, 7⟩] s (inst974 s) := by
  apply wrapperAt e.geometry (size os _) 974 ⟨.lea .q .rdi {base := some .rbp, disp := 128}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst974
  all_goals try rfl

def inst981 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 0,rip := s.rip+9}

theorem at_inst981 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 981) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩] s (inst981 s) := by
  apply wrapperAt e.geometry (size os _) 981 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst981
  all_goals try rfl

def inst990 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 4,rip := s.rip+9}

theorem at_inst990 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 990) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 4), 9⟩] s (inst990 s) := by
  apply wrapperAt e.geometry (size os _) 990 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 4), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst990
  all_goals try rfl

def inst999 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst999 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 999) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst999 s) := by
  apply wrapperAt e.geometry (size os _) 999 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst999
  all_goals try rfl

def inst1009 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+(-104))

theorem at_inst1009 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1009) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-104)), 2⟩] s (inst1009 s) := by
  apply wrapperAt e.geometry (size os _) 1009 ⟨.jmp (.rel (-104)), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1009
  all_goals try rfl

end Quic.StreamOut.X86_64
