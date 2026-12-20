import Proofs.QuicFramesOutX86Branch
import Proofs.QuicFramesOutX86Prepare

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

def inst283 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 512) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst283 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 283) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 512), 8⟩] s (inst283 s) := by
  apply wrapperAt e.geometry (size os _) 283 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 512), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst283
  all_goals try rfl

def inst291 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+945) else {s with rip := s.rip+6}

theorem at_inst291 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 291) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 945, 6⟩] s (inst291 s) := by
  apply wrapperAt e.geometry (size os _) 291 ⟨.jcc .e 945, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst291
  all_goals try rfl

def inst297 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst297 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 297) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst297 s) := by
  apply wrapperAt e.geometry (size os _) 297 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst297
  all_goals try rfl

def inst300 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 300) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) 300 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst300
  all_goals try rfl

def inst303 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 24 s.flags,rip := s.rip+4}

theorem at_inst303 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 303) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 24), 4⟩] s (inst303 s) := by
  apply wrapperAt e.geometry (size os _) 303 ⟨.bin .cmp .q (.reg .rax) (.imm 24), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst303
  all_goals try rfl

def inst307 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+929) else {s with rip := s.rip+6}

theorem at_inst307 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 307) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 929, 6⟩] s (inst307 s) := by
  apply wrapperAt e.geometry (size os _) 307 ⟨.jcc .b 929, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst307
  all_goals try rfl

end Quic.FramesOut.X86_64
