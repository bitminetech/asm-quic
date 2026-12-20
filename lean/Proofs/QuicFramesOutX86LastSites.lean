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

def inst457 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 2 s.flags,rip := s.rip+4}

theorem at_inst457 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 457) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩] s (inst457 s) := by
  apply wrapperAt e.geometry (size os _) 457 ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst457
  all_goals try rfl

def inst461 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+128) else {s with rip := s.rip+6}

theorem at_inst461 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 461) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 128, 6⟩] s (inst461 s) := by
  apply wrapperAt e.geometry (size os _) 461 ⟨.jcc .e 128, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst461
  all_goals try rfl

def inst526 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 1 s.flags,rip := s.rip+4}

theorem at_inst526 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 526) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩] s (inst526 s) := by
  apply wrapperAt e.geometry (size os _) 526 ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst526
  all_goals try rfl

def inst530 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+63) else {s with rip := s.rip+2}

theorem at_inst530 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 530) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 63, 2⟩] s (inst530 s) := by
  apply wrapperAt e.geometry (size os _) 530 ⟨.jcc .e 63, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst530
  all_goals try rfl

end Quic.FramesOut.X86_64
