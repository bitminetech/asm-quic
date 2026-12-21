import Proofs.QuicStreamTellX86Compact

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

def inst490 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst490 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 490) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst490 s) := by
  apply wrapperAt e.geometry (size os _) 490 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst490
  all_goals try rfl

def inst493 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+16) s.regs.rcx,rip := s.rip+4}

theorem at_inst493 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 493) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rcx), 4⟩] s (inst493 s) := by
  apply wrapperAt e.geometry (size os _) 493 ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst493
  all_goals try rfl

def inst497 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+8) (s.mem.readSize .q (s.regs.r13+8)+s.regs.rax),flags := Flags.add .q (s.mem.readSize .q (s.regs.r13+8)) s.regs.rax s.flags,rip := s.rip+4}

theorem at_inst497 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 497) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.mem {base := some .r13, disp := 8}) (.reg .rax), 4⟩] s (inst497 s) := by
  apply wrapperAt e.geometry (size os _) 497 ⟨.bin .add .q (.mem {base := some .r13, disp := 8}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst497
  all_goals try rfl

def inst501 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r13+24},rip := s.rip+4}

theorem at_inst501 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 501) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩] s (inst501 s) := by
  apply wrapperAt e.geometry (size os _) 501 ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst501
  all_goals try rfl

def inst505 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rdi+s.regs.rax},rip := s.rip+4}

theorem at_inst505 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 505) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rdi, index := some .rax}, 4⟩] s (inst505 s) := by
  apply wrapperAt e.geometry (size os _) 505 ⟨.lea .q .rsi {base := some .rdi, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst505
  all_goals try rfl

def inst509 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rcx},rip := s.rip+3}

theorem at_inst509 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 509) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩] s (inst509 s) := by
  apply wrapperAt e.geometry (size os _) 509 ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst509
  all_goals try rfl

def inst512 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 512) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) 512 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst512
  all_goals try rfl

def inst517 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst517 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 517) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst517 s) := by
  apply wrapperAt e.geometry (size os _) 517 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst517
  all_goals try rfl

def inst520 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+600)

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 520) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 600), 5⟩] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) 520 ⟨.jmp (.rel 600), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst520
  all_goals try rfl

end Quic.StreamTell.X86_64
