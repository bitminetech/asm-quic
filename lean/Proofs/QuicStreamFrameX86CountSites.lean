import Proofs.QuicStreamFrameX86Sized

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

def inst200 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r13+16)},rip := s.rip+4}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 200) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 16}), 4⟩] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) 200 ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst200
  all_goals try rfl

def inst204 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.r13+8)},rip := s.rip+4}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 204) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .r13, disp := 8}), 4⟩] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) 204 ⟨.mov .q (.reg .rsi) (.mem {base := some .r13, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst204
  all_goals try rfl

def inst208 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 208) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) 208 ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst208
  all_goals try rfl

def inst211 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+14) else {s with rip := s.rip+2}

theorem at_inst211 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 211) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 14, 2⟩] s (inst211 s) := by
  apply wrapperAt e.geometry (size os _) 211 ⟨.jcc .ae 14, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst211
  all_goals try rfl

def inst213 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rcx s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst213 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 213) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩] s (inst213 s) := by
  apply wrapperAt e.geometry (size os _) 213 ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst213
  all_goals try rfl

def inst216 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+272) else {s with rip := s.rip+6}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 216) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 272, 6⟩] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) 216 ⟨.jcc .e 272, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst216
  all_goals try rfl

def inst222 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rcx},rip := s.rip+3}

theorem at_inst222 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 222) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩] s (inst222 s) := by
  apply wrapperAt e.geometry (size os _) 222 ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst222
  all_goals try rfl

def inst225 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst225 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 225) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩] s (inst225 s) := by
  apply wrapperAt e.geometry (size os _) 225 ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst225
  all_goals try rfl

end Quic.StreamFrame.X86_64
