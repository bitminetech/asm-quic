import Proofs.QuicAppFramesX86ThroughGate

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst119 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst119 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 119) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst119 s) := by
  apply wrapperAt e.geometry (size os _) 119 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst119
  all_goals try rfl

def inst124 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 124) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) 124 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst124
  all_goals try rfl

def inst127 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+53) else {s with rip := s.rip+2}

theorem at_inst127 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 127) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 53, 2⟩] s (inst127 s) := by
  apply wrapperAt e.geometry (size os _) 127 ⟨.jcc .e 53, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst127
  all_goals try rfl

def inst240 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 240) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) 240 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst240
  all_goals try rfl

def inst245 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst245 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 245) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst245 s) := by
  apply wrapperAt e.geometry (size os _) 245 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst245
  all_goals try rfl

def inst248 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+38) else {s with rip := s.rip+2}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 248) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 38, 2⟩] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) 248 ⟨.jcc .e 38, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst248
  all_goals try rfl

def inst362 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst362 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 362) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst362 s) := by
  apply wrapperAt e.geometry (size os _) 362 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst362
  all_goals try rfl

def inst367 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst367 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 367) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst367 s) := by
  apply wrapperAt e.geometry (size os _) 367 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst367
  all_goals try rfl

def inst370 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+113) else {s with rip := s.rip+2}

theorem at_inst370 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 370) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 113, 2⟩] s (inst370 s) := by
  apply wrapperAt e.geometry (size os _) 370 ⟨.jcc .e 113, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst370
  all_goals try rfl

def inst551 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst551 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 551) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst551 s) := by
  apply wrapperAt e.geometry (size os _) 551 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst551
  all_goals try rfl

def inst556 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst556 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 556) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst556 s) := by
  apply wrapperAt e.geometry (size os _) 556 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst556
  all_goals try rfl

def inst559 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+109) else {s with rip := s.rip+2}

theorem at_inst559 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 559) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 109, 2⟩] s (inst559 s) := by
  apply wrapperAt e.geometry (size os _) 559 ⟨.jcc .e 109, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst559
  all_goals try rfl

def inst736 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst736 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 736) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst736 s) := by
  apply wrapperAt e.geometry (size os _) 736 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst736
  all_goals try rfl

def inst741 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst741 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 741) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst741 s) := by
  apply wrapperAt e.geometry (size os _) 741 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst741
  all_goals try rfl

def inst744 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+109) else {s with rip := s.rip+2}

theorem at_inst744 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 744) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 109, 2⟩] s (inst744 s) := by
  apply wrapperAt e.geometry (size os _) 744 ⟨.jcc .e 109, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst744
  all_goals try rfl

end Quic.AppFrames.X86_64
