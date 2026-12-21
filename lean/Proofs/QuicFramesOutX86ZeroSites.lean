import Proofs.QuicFramesOutX86Transfer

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

def inst432 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.rax 0,rip := s.rip+3}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 432) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rax}) (.imm 0), 3⟩] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) 432 ⟨.mov .b (.mem {base := some .rax}) (.imm 0), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst432
  all_goals try rfl

def inst435 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax+1},rip := s.rip+4}

theorem at_inst435 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 435) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r12 {base := some .rax, disp := 1}, 4⟩] s (inst435 s) := by
  apply wrapperAt e.geometry (size os _) 435 ⟨.lea .q .r12 {base := some .rax, disp := 1}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst435
  all_goals try rfl

def inst439 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 1024) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst439 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 439) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 1024), 8⟩] s (inst439 s) := by
  apply wrapperAt e.geometry (size os _) 439 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 1024), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst439
  all_goals try rfl

def inst447 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+8) else {s with rip := s.rip+2}

theorem at_inst447 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 447) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 8, 2⟩] s (inst447 s) := by
  apply wrapperAt e.geometry (size os _) 447 ⟨.jcc .ne 8, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst447
  all_goals try rfl

def inst449 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 0,rip := s.rip+5}

theorem at_inst449 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 449) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 0), 5⟩] s (inst449 s) := by
  apply wrapperAt e.geometry (size os _) 449 ⟨.mov .b (.mem {base := some .r12}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst449
  all_goals try rfl

def inst454 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst454 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 454) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r12), 3⟩] s (inst454 s) := by
  apply wrapperAt e.geometry (size os _) 454 ⟨.un .inc .q (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst454
  all_goals try rfl

end Quic.FramesOut.X86_64
