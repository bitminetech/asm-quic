import Proofs.QuicFramesOutX86ThroughCrypto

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

def inst1230 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709543423),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709543423) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst1230 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1230) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbx,disp := 72}) (.imm (-8193)), 8⟩] s (inst1230 s) := by
  apply wrapperAt e.geometry (size os _) 1230 ⟨.bin .and .q (.mem {base := some .rbx,disp := 72}) (.imm (-8193)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1230
  all_goals try rfl

def inst1238 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.r14 (s.mem.readSize .q s.regs.r14 &&& 18446744073709551607),flags := Flags.logic .q (s.mem.readSize .q s.regs.r14 &&& 18446744073709551607) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst1238 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1238) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .r14}) (.imm (-9)), 4⟩] s (inst1238 s) := by
  apply wrapperAt e.geometry (size os _) 1238 ⟨.bin .and .q (.mem {base := some .r14}) (.imm (-9)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1238
  all_goals try rfl

end Quic.FramesOut.X86_64
