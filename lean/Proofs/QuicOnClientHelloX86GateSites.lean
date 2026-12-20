import Proofs.QuicOnClientHelloX86LoopAt

namespace Quic.OnClientHello.X86_64

open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst823 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst823 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 823) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩] s (inst823 s) := by
  apply wrapperAt e.geometry (size os _) 823 ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst823
  all_goals try rfl

def inst826 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+1479) else {s with rip := s.rip+6}

theorem at_inst826 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 826) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 1479, 6⟩] s (inst826 s) := by
  apply wrapperAt e.geometry (size os _) 826 ⟨.jcc .ae 1479, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst826
  all_goals try rfl

end Quic.OnClientHello.X86_64
