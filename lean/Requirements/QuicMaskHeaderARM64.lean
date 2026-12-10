import Models.QuicMaskHeaderARM64
import Proofs.Baseline
import Requirements.QuicMaskHeader

namespace Quic.MaskHeader.ARM64

open Arm64

def ptr (s : State) (index : BitVec 5) := s.readReg64 (.gpr index)
def wordAt (s : State) (index : BitVec 5) := s.mem.read64 (ptr s index)

def validWord (p : Word64) : Prop :=
  p.toNat % 8 = 0 ∧ (Quic.Baseline.Region.mk p 8).Valid

def separate (a : Word64) (n : Nat) (b : Word64) (m : Nat) : Prop :=
  ∀ i j, i < n → j < m → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

structure Entry (base : Word64) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  returnAligned : (ptr s 00).toNat % 4 = 0
  stackAligned : s.sp.toNat % 16 = 0
  codeExtent : (Quic.Baseline.Region.mk base (4 * words.length)).Valid
  stateExtent : validWord (ptr s 0)
  widthExtent : validWord (ptr s 1)
  maskExtent : validWord (ptr s 2)
  outputCode : separate base (4 * words.length) (ptr s 0) 8
  stateInputs : ∀ r : Fin 3, r ≠ 0 → separate (ptr s (BitVec.ofNat 5 r.val)) 8 (ptr s 0) 8
  stateReadable : s.mem.canRead (ptr s 0) 8 = true
  widthReadable : s.mem.canRead (ptr s 1) 8 = true
  maskReadable : s.mem.canRead (ptr s 2) 8 = true
  outputWritable : s.mem.canWrite (ptr s 0) 8 = true
  widthValid : ValidWidth (wordAt s 1)

def outputMemory (s : State) : Memory :=
  s.mem.write64 (ptr s 0) (referenceWord (wordAt s 0) (wordAt s 1) (wordAt s 2))

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = ptr s 00 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = 0 ∧
  (∀ r : BitVec 5, (0 < r.toNat ∧ r.toNat ≤ 8) ∨ 13 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧ ambient t = ambient s

/-- The fixed trace includes three reads and one write. The addresses are ABI inputs. -/
def fixedTrace (base : Word64) (s : State) : List Event :=
  (List.range words.length).map fun offset =>
    (base + BitVec.ofNat 64 (4 * offset),
     match offset with
     | 0 => some (ptr s 0, 8)
     | 1 => some (ptr s 1, 8)
     | 11 => some (ptr s 2, 8)
     | _ => none,
     if offset = 14 then some (ptr s 0, 8) else none)

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched (program base) s (fixedTrace base s) t ∧
    t.mem = outputMemory s ∧ NormalReturn s t

/-- All three input words, previous output bytes and unrelated state may differ. -/
def SamePublicInputs (base : Word64) (s t : State) : Prop :=
  Entry base s ∧ Entry base t ∧
  (∀ r : Fin 3, ptr s (BitVec.ofNat 5 r.val) = ptr t (BitVec.ofNat 5 r.val)) ∧
  ptr s 00 = ptr t 30

def PublicTrace : Prop := ∀ base s t, SamePublicInputs base s t →
  ∃ s' t' trace, Fetched (program base) s trace s' ∧ Fetched (program base) t trace t' ∧
    NormalReturn s s' ∧ NormalReturn t t'

end Quic.MaskHeader.ARM64
