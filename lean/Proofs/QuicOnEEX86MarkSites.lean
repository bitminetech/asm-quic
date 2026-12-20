import Proofs.QuicOnEEX86Classify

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

def inst493 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 2) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst493 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 493) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 2), 4⟩] s (inst493 s) := by
  apply wrapperAt e.geometry (size os _) 493 ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst493
  all_goals try rfl

def inst497 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+49) else {s with rip := s.rip+2}

theorem at_inst497 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 497) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 49, 2⟩] s (inst497 s) := by
  apply wrapperAt e.geometry (size os _) 497 ⟨.jcc .ne 49, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst497
  all_goals try rfl

def inst499 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rax,rip := s.rip+5}

theorem at_inst499 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 499) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩] s (inst499 s) := by
  apply wrapperAt e.geometry (size os _) 499 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst499
  all_goals try rfl

def inst504 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rcx,rip := s.rip+5}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 504) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) 504 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst504
  all_goals try rfl

def inst509 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 2
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst509 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 509) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 2), 5⟩] s (inst509 s) := by
  apply wrapperAt e.geometry (size os _) 509 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst509
  all_goals try rfl

def inst514 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-374))

theorem at_inst514 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 514) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-374)), 5⟩] s (inst514 s) := by
  apply wrapperAt e.geometry (size os _) 514 ⟨.jmp (.rel (-374)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst514
  all_goals try rfl

end Quic.OnEE.X86_64
