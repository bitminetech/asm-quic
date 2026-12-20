import Proofs.QuicFramesOutX86CloseChoice

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst595 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551103),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551103) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst595 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 595) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-513)), 8⟩] s (inst595 s) := by
  apply wrapperAt e.geometry (size os _) 595 ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-513)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst595
  all_goals try rfl

def inst603 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+634)

theorem at_inst603 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 603) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 634), 5⟩] s (inst603 s) := by
  apply wrapperAt e.geometry (size os _) 603 ⟨.jmp (.rel 634), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst603
  all_goals try rfl

end Quic.FramesOut.X86_64
