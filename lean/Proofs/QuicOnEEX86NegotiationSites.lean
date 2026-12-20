import Proofs.QuicOnEEX86CheckALPN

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

def inst457 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+40)) 0 s.flags,rip := s.rip+6}

theorem at_inst457 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 457) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 6⟩] s (inst457 s) := by
  apply wrapperAt e.geometry (size os _) 457 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst457
  all_goals try rfl

def inst463 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+90) else {s with rip := s.rip+2}

theorem at_inst463 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 463) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 90, 2⟩] s (inst463 s) := by
  apply wrapperAt e.geometry (size os _) 463 ⟨.jcc .e 90, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst463
  all_goals try rfl

def inst465 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 1) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst465 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 465) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 1), 4⟩] s (inst465 s) := by
  apply wrapperAt e.geometry (size os _) 465 ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst465
  all_goals try rfl

def inst469 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+77) else {s with rip := s.rip+2}

theorem at_inst469 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 469) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 77, 2⟩] s (inst469 s) := by
  apply wrapperAt e.geometry (size os _) 469 ⟨.jcc .ne 77, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst469
  all_goals try rfl

def inst471 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 1
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst471 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 471) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 1), 5⟩] s (inst471 s) := by
  apply wrapperAt e.geometry (size os _) 471 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst471
  all_goals try rfl

def inst476 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-336))

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 476) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-336)), 5⟩] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) 476 ⟨.jmp (.rel (-336)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst476
  all_goals try rfl

end Quic.OnEE.X86_64
