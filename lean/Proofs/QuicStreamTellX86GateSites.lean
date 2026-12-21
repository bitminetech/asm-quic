import Proofs.QuicStreamTellX86Prepare
import Proofs.QuicStreamTellX86Return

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

def inst46 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b (s.regs.rbp+48) &&& 2) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst46 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 46) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 2), 4⟩] s (inst46 s) := by
  apply wrapperAt e.geometry (size os _) 46 ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst46
  all_goals try rfl

def inst50 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+154) else {s with rip := s.rip+6}

theorem at_inst50 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 50) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 154, 6⟩] s (inst50 s) := by
  apply wrapperAt e.geometry (size os _) 50 ⟨.jcc .e 154, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst50
  all_goals try rfl

def inst56 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbp+32)) (-1) s.flags,rip := s.rip+5}

theorem at_inst56 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 56) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 32}) (.imm (-1)), 5⟩] s (inst56 s) := by
  apply wrapperAt e.geometry (size os _) 56 ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 32}) (.imm (-1)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst56
  all_goals try rfl

def inst61 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+10) else {s with rip := s.rip+2}

theorem at_inst61 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 61) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 10, 2⟩] s (inst61 s) := by
  apply wrapperAt e.geometry (size os _) 61 ⟨.jcc .ne 10, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst61
  all_goals try rfl

def inst63 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b (s.regs.rbp+48) &&& 1) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst63 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 63) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 1), 4⟩] s (inst63 s) := by
  apply wrapperAt e.geometry (size os _) 63 ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst63
  all_goals try rfl

def inst67 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+137) else {s with rip := s.rip+6}

theorem at_inst67 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 67) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 137, 6⟩] s (inst67 s) := by
  apply wrapperAt e.geometry (size os _) 67 ⟨.jcc .e 137, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst67
  all_goals try rfl

def inst210 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b (s.regs.rbp+48) &&& 2) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst210 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 210) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 2), 4⟩] s (inst210 s) := by
  apply wrapperAt e.geometry (size os _) 210 ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst210
  all_goals try rfl

def inst214 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+905) else {s with rip := s.rip+6}

theorem at_inst214 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 214) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 905, 6⟩] s (inst214 s) := by
  apply wrapperAt e.geometry (size os _) 214 ⟨.jcc .ne 905, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst214
  all_goals try rfl

def inst1125 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst1125 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1125) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst1125 s) := by
  apply wrapperAt e.geometry (size os _) 1125 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1125
  all_goals try rfl

end Quic.StreamTell.X86_64
