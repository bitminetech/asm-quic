import Models.QuicMaskHeaderX86_64
import Requirements.QuicMaskHeader
import Proofs.Baseline

namespace Quic.MaskHeader.X86_64
open X86

def argument (s : Cpu) : Fin 3 → Val
  | 0 => s.regs.rdi
  | 1 => s.regs.rsi
  | _ => s.regs.rdx

def readArgument (s : Cpu) (r : Fin 3) : Val :=
  s.mem.readSize .q (argument s r)

def separated (a : Val) (n : Nat) (b : Val) (m : Nat) : Prop :=
  ∀ i j, i < n → j < m → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

structure Entry (base : Val) (s : Cpu) (readable writable executable : Val → Prop) : Prop where
  running : s.ms = none
  image : memoryImage base s.mem = byteImage
  ip : s.rip = base
  canonicalCode : ∀ i, i < byteImage.length → canonical (base + BitVec.ofNat 64 i) = true
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  aligned : ∀ i, (argument s i).toNat % 8 = 0
  stack : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  argumentExtent : ∀ r, (Quic.Baseline.Region.mk (argument s r) 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base byteImage.length).Valid
  stackExtent : (Quic.Baseline.Region.mk s.regs.rsp 8).Valid
  argsReadable : ∀ r : Fin 3, ∀ i, i < 8 → readable (argument s r + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (argument s 0 + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → executable (base + BitVec.ofNat 64 i)
  stateInputs : ∀ r : Fin 3, r ≠ 0 → separated (argument s r) 8 (argument s 0) 8
  outputStack : separated s.regs.rsp 8 (argument s 0) 8
  outputCode : separated base byteImage.length (argument s 0) 8
  widthValid : ValidWidth (readArgument s 1)

def resultMemory (s : Cpu) : Mem :=
  s.mem.writeSize .q (argument s 0)
    (referenceWord (readArgument s 0) (readArgument s 1) (readArgument s 2))

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

/-- The fixed trace lists every instruction address and each explicit load or
store. The stack access is the final return. -/
def fixedTrace (base : Val) (s : Cpu) : List Event :=
  sites.map fun i =>
    (base + BitVec.ofNat 64 i,
     match i with
     | 0 => some (argument s 0, 8)
     | 3 => some (argument s 1, 8)
     | 43 => some (argument s 2, 8)
     | 54 => some (s.regs.rsp, 8)
     | _ => none,
     if i = 49 then some (argument s 0, 8) else none)

def Contract : Prop := ∀ base s r w x, Entry base s r w x →
  ∃ t, Fetched base s (fixedTrace base s) t ∧ t.mem = resultMemory s ∧ NormalReturn s t

def SamePublicInputs (s t : Cpu) : Prop :=
  (∀ r, argument s r = argument t r) ∧
  s.regs.rsp = t.regs.rsp ∧ s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp

def PublicTrace : Prop := ∀ base s t r w x, Entry base s r w x → Entry base t r w x → SamePublicInputs s t →
  ∃ s' t' trace, Fetched base s trace s' ∧ Fetched base t trace t' ∧ NormalReturn s s' ∧ NormalReturn t t'

end Quic.MaskHeader.X86_64
