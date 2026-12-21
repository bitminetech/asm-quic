import Proofs.QuicFramesOutX86ThroughGate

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

def inst666 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+120)},rip := s.rip+5}

theorem at_inst666 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 666) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 120}), 5⟩] s (inst666 s) := by
  apply wrapperAt e.geometry (size os _) 666 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 120}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst666
  all_goals try rfl

def inst671 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst671 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 671) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst671 s) := by
  apply wrapperAt e.geometry (size os _) 671 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst671
  all_goals try rfl

def inst674 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+349) else {s with rip := s.rip+6}

theorem at_inst674 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 674) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 349, 6⟩] s (inst674 s) := by
  apply wrapperAt e.geometry (size os _) 674 ⟨.jcc .e 349, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst674
  all_goals try rfl

def inst1199 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+120)},rip := s.rip+5}

theorem at_inst1199 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1199) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 120}), 5⟩] s (inst1199 s) := by
  apply wrapperAt e.geometry (size os _) 1199 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 120}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1199
  all_goals try rfl

def inst1204 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst1204 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1204) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst1204 s) := by
  apply wrapperAt e.geometry (size os _) 1204 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1204
  all_goals try rfl

def inst1207 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+33) else {s with rip := s.rip+2}

theorem at_inst1207 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1207) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 33, 2⟩] s (inst1207 s) := by
  apply wrapperAt e.geometry (size os _) 1207 ⟨.jcc .e 33, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1207
  all_goals try rfl

end Quic.FramesOut.X86_64
