import Proofs.QuicTPReadX86Init

namespace Quic.TPRead.X86_64

open X86
open Quic.Baseline Quic.TPRead.Registered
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

def exit0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 8}, rip := s.rip+5}

theorem atExit0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1441) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 8), 5⟩] s (exit0 s) := by
  apply wrapperAt e.geometry (size os _) 1441 ⟨.mov .d (.reg .rax) (.imm 8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit0
  all_goals try rfl

def exit1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+200}, flags := Flags.add .q s.regs.rsp 200 s.flags, rip := s.rip+7}

theorem atExit1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1446) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩] s (exit1 s) := by
  apply wrapperAt e.geometry (size os _) 1446 ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit1
  all_goals try rfl

def exit2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r15 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem atExit2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1453) :
    Path engine os.profile a.b [observe s ⟨.pop .q (.reg .r15), 2⟩] s (exit2 s) := by
  apply wrapperAt e.geometry (size os _) 1453 ⟨.pop .q (.reg .r15), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit2
  all_goals try rfl

def exit3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r14 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem atExit3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1455) :
    Path engine os.profile a.b [observe s ⟨.pop .q (.reg .r14), 2⟩] s (exit3 s) := by
  apply wrapperAt e.geometry (size os _) 1455 ⟨.pop .q (.reg .r14), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit3
  all_goals try rfl

def exit4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r13 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem atExit4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1457) :
    Path engine os.profile a.b [observe s ⟨.pop .q (.reg .r13), 2⟩] s (exit4 s) := by
  apply wrapperAt e.geometry (size os _) 1457 ⟨.pop .q (.reg .r13), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit4
  all_goals try rfl

def exit5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r12 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem atExit5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1459) :
    Path engine os.profile a.b [observe s ⟨.pop .q (.reg .r12), 2⟩] s (exit5 s) := by
  apply wrapperAt e.geometry (size os _) 1459 ⟨.pop .q (.reg .r12), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit5
  all_goals try rfl

def exit6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, rbp := s.mem.readSize .q s.regs.rsp}, rip := s.rip+1}

theorem atExit6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1461) :
    Path engine os.profile a.b [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (exit6 s) := by
  apply wrapperAt e.geometry (size os _) 1461 ⟨.pop .q (.reg .rbp), 1⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit6
  all_goals try rfl

def exit7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, rbx := s.mem.readSize .q s.regs.rsp}, rip := s.rip+1}

theorem atExit7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1462) :
    Path engine os.profile a.b [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (exit7 s) := by
  apply wrapperAt e.geometry (size os _) 1462 ⟨.pop .q (.reg .rbx), 1⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit7
  all_goals try rfl

def exit8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem atExit8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1463)
    (valid : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Path engine os.profile a.b [observe s ⟨.ret, 1⟩] s (exit8 s) := by
  apply wrapperAt e.geometry (size os _) 1463 ⟨.ret, 1⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exit8
  all_goals try rfl

end Quic.TPRead.X86_64
