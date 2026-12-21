import Proofs.QuicStreamTellX86PublishHeap

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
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

def inst453 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q s.regs.r13},rip := s.rip+4}

theorem at_inst453 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 453) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r13}), 4⟩] s (inst453 s) := by
  apply wrapperAt e.geometry (size os _) 453 ⟨.mov .q (.reg .rcx) (.mem {base := some .r13}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst453
  all_goals try rfl

def inst457 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+304) s.regs.rcx,rip := s.rip+7}

theorem at_inst457 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 457) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 304}) (.reg .rcx), 7⟩] s (inst457 s) := by
  apply wrapperAt e.geometry (size os _) 457 ⟨.mov .q (.mem {base := some .rbp, disp := 304}) (.reg .rcx), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst457
  all_goals try rfl

def inst464 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 464) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) 464 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst464
  all_goals try rfl

def inst467 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi,rip := s.rip+5}

theorem at_inst467 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 467) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (inst467 s) := by
  apply wrapperAt e.geometry (size os _) 467 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst467
  all_goals try rfl

def inst472 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 472) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) 472 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst472
  all_goals try rfl

def inst477 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst477 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 477) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst477 s) := by
  apply wrapperAt e.geometry (size os _) 477 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst477
  all_goals try rfl

def inst485 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-270))

theorem at_inst485 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 485) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-270)), 5⟩] s (inst485 s) := by
  apply wrapperAt e.geometry (size os _) 485 ⟨.jmp (.rel (-270)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst485
  all_goals try rfl

end Quic.StreamTell.X86_64
