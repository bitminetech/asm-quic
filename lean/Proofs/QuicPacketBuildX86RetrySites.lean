import Proofs.QuicPacketBuildX86Long

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst198 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 0 s.flags,rip := s.rip+4}

theorem at_inst198 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 198) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 0), 4⟩] s (inst198 s) := by
  apply wrapperAt e.geometry (size os _) 198 ⟨.bin .cmp .q (.reg .rbp) (.imm 0), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst198
  all_goals try rfl

def inst202 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+155) else {s with rip := s.rip+6}

theorem at_inst202 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 202) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 155, 6⟩] s (inst202 s) := by
  apply wrapperAt e.geometry (size os _) 202 ⟨.jcc .ne 155, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst202
  all_goals try rfl

def inst208 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 208) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) 208 ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst208
  all_goals try rfl

def inst210 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem at_inst210 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 210) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩] s (inst210 s) := by
  apply wrapperAt e.geometry (size os _) 210 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst210
  all_goals try rfl

def inst215 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem at_inst215 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 215) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 7, 2⟩] s (inst215 s) := by
  apply wrapperAt e.geometry (size os _) 215 ⟨.jcc .ne 7, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst215
  all_goals try rfl

def inst217 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbx+336)},rip := s.rip+7}

theorem at_inst217 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 217) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 336}), 7⟩] s (inst217 s) := by
  apply wrapperAt e.geometry (size os _) 217 ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 336}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst217
  all_goals try rfl

def inst224 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13+1176},rip := s.rip+7}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 224) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .r13, disp := 1176}, 7⟩] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) 224 ⟨.lea .q .rcx {base := some .r13, disp := 1176}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst224
  all_goals try rfl

def inst231 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst231 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 231) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst231 s) := by
  apply wrapperAt e.geometry (size os _) 231 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst231
  all_goals try rfl

def inst234 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rsi s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst234 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 234) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rsi) (.reg .rcx), 3⟩] s (inst234 s) := by
  apply wrapperAt e.geometry (size os _) 234 ⟨.bin .cmp .q (.reg .rsi) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst234
  all_goals try rfl

def inst237 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+291) else {s with rip := s.rip+6}

theorem at_inst237 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 237) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 291, 6⟩] s (inst237 s) := by
  apply wrapperAt e.geometry (size os _) 237 ⟨.jcc .a 291, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst237
  all_goals try rfl

end Quic.PacketBuild.X86_64
