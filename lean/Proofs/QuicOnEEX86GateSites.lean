import Proofs.QuicOnEEX86LoopAt

namespace Quic.OnEE.X86_64

open X86
open Quic.Baseline Quic.OnEE.Registered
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

def inst145 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst145 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 145) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩] s (inst145 s) := by
  apply wrapperAt e.geometry (size os _) 145 ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst145
  all_goals try rfl

def inst148 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+365) else {s with rip := s.rip+6}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 148) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 365, 6⟩] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) 148 ⟨.jcc .ae 365, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst148
  all_goals try rfl

def inst519 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 1) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst519 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 519) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 1), 4⟩] s (inst519 s) := by
  apply wrapperAt e.geometry (size os _) 519 ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst519
  all_goals try rfl

def inst523 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem at_inst523 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 523) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 30, 2⟩] s (inst523 s) := by
  apply wrapperAt e.geometry (size os _) 523 ⟨.jcc .e 30, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst523
  all_goals try rfl

def inst525 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 2) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst525 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 525) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 2), 4⟩] s (inst525 s) := by
  apply wrapperAt e.geometry (size os _) 525 ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst525
  all_goals try rfl

def inst529 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+31) else {s with rip := s.rip+2}

theorem at_inst529 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 529) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 31, 2⟩] s (inst529 s) := by
  apply wrapperAt e.geometry (size os _) 529 ⟨.jcc .e 31, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst529
  all_goals try rfl

end Quic.OnEE.X86_64
