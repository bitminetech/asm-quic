import Proofs.QuicStreamOutX86DataAt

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

def inst893 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 2048) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst893 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 893) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 2048), 8⟩] s (inst893 s) := by
  apply wrapperAt e.geometry (size os _) 893 ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 2048), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst893
  all_goals try rfl

def inst901 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+432) else {s with rip := s.rip+6}

theorem at_inst901 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 901) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 432, 6⟩] s (inst901 s) := by
  apply wrapperAt e.geometry (size os _) 901 ⟨.jcc .ne 432, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst901
  all_goals try rfl

def inst1011 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 128) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst1011 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1011) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 128), 8⟩] s (inst1011 s) := by
  apply wrapperAt e.geometry (size os _) 1011 ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 128), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1011
  all_goals try rfl

def inst1019 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+36) else {s with rip := s.rip+2}

theorem at_inst1019 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1019) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 36, 2⟩] s (inst1019 s) := by
  apply wrapperAt e.geometry (size os _) 1019 ⟨.jcc .e 36, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1019
  all_goals try rfl

end Quic.StreamOut.X86_64
