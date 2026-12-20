import Proofs.QuicStreamFrameX86Blocked

namespace Quic.StreamFrame.X86_64

open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst88 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.r13},rip := s.rip+4}

theorem at_inst88 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 88) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r13}), 4⟩] s (inst88 s) := by
  apply wrapperAt e.geometry (size os _) 88 ⟨.mov .q (.reg .rax) (.mem {base := some .r13}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst88
  all_goals try rfl

def inst92 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := s.regs.rax >>> 48}, flags := Flags.shiftFlags .shr .q s.regs.rax (s.regs.rax >>> 48) 48 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst92 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 92) :
    Path engine os.profile a.b [observe s ⟨.shift .shr .q (.reg .rax) (.imm8 48), 4⟩] s (inst92 s) := by
  apply wrapperAt e.geometry (size os _) 92 ⟨.shift .shr .q (.reg .rax) (.imm8 48), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst92
  all_goals try rfl

def inst96 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+399) else {s with rip := s.rip+6}

theorem at_inst96 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 96) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 399, 6⟩] s (inst96 s) := by
  apply wrapperAt e.geometry (size os _) 96 ⟨.jcc .ne 399, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst96
  all_goals try rfl

def inst102 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r13+8)},rip := s.rip+4}

theorem at_inst102 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 102) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 8}), 4⟩] s (inst102 s) := by
  apply wrapperAt e.geometry (size os _) 102 ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst102
  all_goals try rfl

def inst106 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax ||| s.mem.readSize .q (s.regs.r13+16)},flags := Flags.logic .q (s.regs.rax ||| s.mem.readSize .q (s.regs.r13+16)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst106 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 106) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩] s (inst106 s) := by
  apply wrapperAt e.geometry (size os _) 106 ⟨.bin .or .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst106
  all_goals try rfl

def inst110 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+363) else {s with rip := s.rip+6}

theorem at_inst110 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 110) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 363, 6⟩] s (inst110 s) := by
  apply wrapperAt e.geometry (size os _) 110 ⟨.jcc .e 363, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst110
  all_goals try rfl

end Quic.StreamFrame.X86_64
