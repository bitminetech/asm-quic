import Proofs.QuicAppFramesX86Fields

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst137 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551551),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551551) s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst137 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 137) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-65)), 5⟩] s (inst137 s) := by
  apply wrapperAt e.geometry (size os _) 137 ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-65)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst137
  all_goals try rfl

def inst271 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709535231),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709535231) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst271 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 271) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-16385)), 8⟩] s (inst271 s) := by
  apply wrapperAt e.geometry (size os _) 271 ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-16385)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst271
  all_goals try rfl

def inst622 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551487),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551487) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst622 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 622) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-129)), 8⟩] s (inst622 s) := by
  apply wrapperAt e.geometry (size os _) 622 ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-129)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst622
  all_goals try rfl

def inst807 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551359),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551359) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst807 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 807) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-257)), 8⟩] s (inst807 s) := by
  apply wrapperAt e.geometry (size os _) 807 ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-257)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst807
  all_goals try rfl

end Quic.AppFrames.X86_64
