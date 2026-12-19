import Proofs.QuicTPReadX86CopyWindow
import Proofs.QuicTPReadArguments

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


def readOffset : ReadKind → Nat
  | .tag => 123
  | .size => 255
  | .integer => 512

def read0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi s.regs.rsi s.flags,rip := s.rip+3}

theorem readPath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 0)) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩] s (read0 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 0) ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read0
  all_goals try rfl

def read1 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+103) else {s with rip := s.rip+2}

theorem readPath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 3)) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 103, 2⟩] s (read1 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 3) ⟨.jcc .ae 103, 2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read1
  all_goals try rfl

def read2 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem readPath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 5)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (read2 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 5) ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read2
  all_goals try rfl

def read3 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem readPath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 10)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (read3 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 10) ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read3
  all_goals try rfl

def read4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsi},rip := s.rip+3}

theorem readPath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 15)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩] s (read4 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 15) ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read4
  all_goals try rfl

def read5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8-s.regs.rdi},flags := Flags.sub .q s.regs.r8 s.regs.rdi s.flags,rip := s.rip+3}

theorem readPath5 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 18)) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩] s (read5 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 18) ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read5
  all_goals try rfl

def read6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 8},rip := s.rip+5}

theorem readPath6 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 21)) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩] s (read6 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 21) ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read6
  all_goals try rfl

def read7 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.rcx s.flags,rip := s.rip+3}

theorem readPath7 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 26)) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩] s (read7 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 26) ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read7
  all_goals try rfl

def read8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := if Cc.a.eval s.flags then s.regs.rcx else s.regs.r8},rip := s.rip+4}

theorem readPath8 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 29)) :
    Path engine os.profile a.b [observe s ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩] s (read8 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 29) ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read8
  all_goals try rfl

def read9 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.r8,rip := s.rip+5}

theorem readPath9 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 33)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩] s (read9 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 33) ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read9
  all_goals try rfl

def read10 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+3}

theorem readPath10 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 38)) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] s (read10 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 38) ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read10
  all_goals try rfl

def read11 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32},rip := s.rip+5}

theorem readPath11 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 58)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (read11 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 58) ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read11
  all_goals try rfl

def read12 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+40},rip := s.rip+5}

theorem readPath12 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 63)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (read12 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 63) ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read12
  all_goals try rfl

def read13 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+48},rip := s.rip+5}

theorem readPath13 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 68)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (read13 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 68) ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar read13
  all_goals try rfl

end Quic.TPRead.X86_64
