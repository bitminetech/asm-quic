import Proofs.QuicTPReadX86Tag

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def recover0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+64)},rip := s.rip+5}

theorem recoverPath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 78)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩] s (recover0 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 78) ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar recover0
  all_goals try rfl

def recover1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+72)},rip := s.rip+5}

theorem recoverPath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 83)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩] s (recover1 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 83) ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar recover1
  all_goals try rfl

def recover2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem recoverPath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 88)) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (recover2 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 88) ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar recover2
  all_goals try rfl

def recover3 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2}

theorem recoverPath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 91)) (skip : Cc.ne.eval s.flags = false) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 15, 2⟩] s (recover3 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 91) ⟨.jcc .ne 15, 2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar recover3
  all_goals try rfl

def recover4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+48)},rip := s.rip+5}

theorem recoverPath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 93)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩] s (recover4 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 93) ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar recover4
  all_goals try rfl

def recover5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.rdi},flags := Flags.add .q s.regs.rax s.regs.rdi s.flags,rip := s.rip+3}

theorem recoverPath5 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 98)) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩] s (recover5 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 98) ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar recover5
  all_goals try rfl

def recover6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem recoverPath6 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 101)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 56}), 5⟩] s (recover6 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 101) ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar recover6
  all_goals try rfl

def recover7 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+4}

theorem recoverPath7 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 106)) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 4), 2⟩] s (recover7 s) := by
  apply wrapperAt e.geometry (size os _) (readOffset k + 106) ⟨.jmp (.rel 4), 2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  have canon : canonical (s.rip+2+4) = true := by
    rw [pc];simp only [BitVec.add_assoc]
    have ok := (e.executable _ (e.geometry.site (d := readOffset k + 112) (by rw [size os];cases k <;> decide))).2
    cases k <;> exact ok
  clear pc
  evaluateScalar recover7
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad))

end Quic.TPRead.X86_64
