import Proofs.QuicStreamTellX86OpeningHandles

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

def inst196 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+40)},rip := s.rip+4}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 196) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 40}), 4⟩] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) 196 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 40}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst196
  all_goals try rfl

def inst200 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+32) s.regs.rax,rip := s.rip+5}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 200) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) 200 ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst200
  all_goals try rfl

def inst205 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709551613),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709551613) s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst205 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 205) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-3)), 5⟩] s (inst205 s) := by
  apply wrapperAt e.geometry (size os _) 205 ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-3)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst205
  all_goals try rfl

end Quic.StreamTell.X86_64
