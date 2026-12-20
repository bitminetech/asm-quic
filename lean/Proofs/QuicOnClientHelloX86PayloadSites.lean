import Proofs.QuicOnClientHelloX86ReadHeader

namespace Quic.OnClientHello.X86_64

open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst1053 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13},rip := s.rip+3}

theorem at_inst1053 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1053) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩] s (inst1053 s) := by
  apply wrapperAt e.geometry (size os _) 1053 ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1053
  all_goals try rfl

def inst1056 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst1056 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1056) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst1056 s) := by
  apply wrapperAt e.geometry (size os _) 1056 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1056
  all_goals try rfl

def inst1059 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst1059 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1059) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩] s (inst1059 s) := by
  apply wrapperAt e.geometry (size os _) 1059 ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1059
  all_goals try rfl

def inst1062 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+1396) else {s with rip := s.rip+6}

theorem at_inst1062 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1062) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 1396, 6⟩] s (inst1062 s) := by
  apply wrapperAt e.geometry (size os _) 1062 ⟨.jcc .a 1396, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1062
  all_goals try rfl

def inst1068 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst1068 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1068) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩] s (inst1068 s) := by
  apply wrapperAt e.geometry (size os _) 1068 ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1068
  all_goals try rfl

def inst1072 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rcx},rip := s.rip+3}

theorem at_inst1072 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1072) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩] s (inst1072 s) := by
  apply wrapperAt e.geometry (size os _) 1072 ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1072
  all_goals try rfl

end Quic.OnClientHello.X86_64
