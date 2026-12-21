import Proofs.QuicPacketBuildX86Form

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

def inst389 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+1992)},rip := s.rip+7}

theorem at_inst389 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 389) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1992}), 7⟩] s (inst389 s) := by
  apply wrapperAt e.geometry (size os _) 389 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1992}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst389
  all_goals try rfl

def inst396 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := (Value.trunc .d ((Value.trunc .d s.regs.rax) <<< 2))},flags := Flags.shiftFlags .shl .d (Value.trunc .d s.regs.rax) (Value.trunc .d ((Value.trunc .d s.regs.rax) <<< 2)) 2 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 396) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .d (.reg .rax) (.imm8 2), 3⟩] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) 396 ⟨.shift .shl .d (.reg .rax) (.imm8 2), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst396
  all_goals try rfl

def inst399 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (Value.trunc .d ((Value.trunc .d s.regs.rax) ||| 67))},flags := Flags.logic .d (Value.trunc .d ((Value.trunc .d s.regs.rax) ||| 67)) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst399 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 399) :
    Path engine os.profile a.b [observe s ⟨.bin .or .d (.reg .rax) (.imm 67), 3⟩] s (inst399 s) := by
  apply wrapperAt e.geometry (size os _) 399 ⟨.bin .or .d (.reg .rax) (.imm 67), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst399
  all_goals try rfl

def inst402 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.rdi (Value.trunc .b s.regs.rax),rip := s.rip+2}

theorem at_inst402 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 402) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩] s (inst402 s) := by
  apply wrapperAt e.geometry (size os _) 402 ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst402
  all_goals try rfl

def inst404 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+1},flags := Flags.inc .q s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 404) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .rdi), 3⟩] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) 404 ⟨.un .inc .q (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst404
  all_goals try rfl

def inst407 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbx+104)},rip := s.rip+4}

theorem at_inst407 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 407) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 104}), 4⟩] s (inst407 s) := by
  apply wrapperAt e.geometry (size os _) 407 ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 104}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst407
  all_goals try rfl

def inst411 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx+112},rip := s.rip+4}

theorem at_inst411 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 411) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 112}, 4⟩] s (inst411 s) := by
  apply wrapperAt e.geometry (size os _) 411 ⟨.lea .q .rsi {base := some .rbx, disp := 112}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst411
  all_goals try rfl

def inst415 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst415 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 415) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst415 s) := by
  apply wrapperAt e.geometry (size os _) 415 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst415
  all_goals try rfl

def inst420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 420) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) 420 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst420
  all_goals try rfl

def inst423 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst423 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 423) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst423 s) := by
  apply wrapperAt e.geometry (size os _) 423 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst423
  all_goals try rfl

end Quic.PacketBuild.X86_64
