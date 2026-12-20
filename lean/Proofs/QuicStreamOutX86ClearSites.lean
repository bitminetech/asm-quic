import Proofs.QuicStreamOutX86Emit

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

def inst356 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709551103),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709551103) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 356) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-513)), 8⟩] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) 356 ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-513)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst356
  all_goals try rfl

def inst592 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709550591),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709550591) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst592 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 592) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-1025)), 8⟩] s (inst592 s) := by
  apply wrapperAt e.geometry (size os _) 592 ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-1025)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst592
  all_goals try rfl

def inst885 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709547519),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709547519) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst885 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 885) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-4097)), 8⟩] s (inst885 s) := by
  apply wrapperAt e.geometry (size os _) 885 ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-4097)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst885
  all_goals try rfl

end Quic.StreamOut.X86_64
