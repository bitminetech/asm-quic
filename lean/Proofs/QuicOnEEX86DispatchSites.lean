import Proofs.QuicOnEEX86Extension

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

def inst397 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 16 s.flags,rip := s.rip+6}

theorem at_inst397 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 397) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 16), 6⟩] s (inst397 s) := by
  apply wrapperAt e.geometry (size os _) 397 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 16), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst397
  all_goals try rfl

def inst403 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+76) else {s with rip := s.rip+2}

theorem at_inst403 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 403) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 76, 2⟩] s (inst403 s) := by
  apply wrapperAt e.geometry (size os _) 403 ⟨.jcc .ne 76, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst403
  all_goals try rfl

def inst405 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 9 s.flags,rip := s.rip+4}

theorem at_inst405 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 405) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 9), 4⟩] s (inst405 s) := by
  apply wrapperAt e.geometry (size os _) 405 ⟨.bin .cmp .q (.reg .rdx) (.imm 9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst405
  all_goals try rfl

def inst409 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+140) else {s with rip := s.rip+6}

theorem at_inst409 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 409) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 140, 6⟩] s (inst409 s) := by
  apply wrapperAt e.geometry (size os _) 409 ⟨.jcc .ne 140, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst409
  all_goals try rfl

def inst481 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 57 s.flags,rip := s.rip+6}

theorem at_inst481 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 481) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 57), 6⟩] s (inst481 s) := by
  apply wrapperAt e.geometry (size os _) 481 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 57), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst481
  all_goals try rfl

def inst487 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+(-348)) else {s with rip := s.rip+6}

theorem at_inst487 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 487) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (-348), 6⟩] s (inst487 s) := by
  apply wrapperAt e.geometry (size os _) 487 ⟨.jcc .ne (-348), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst487
  all_goals try rfl

end Quic.OnEE.X86_64
