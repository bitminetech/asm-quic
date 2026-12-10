import Models.QuicPNDecodeARM64Fixed
import Proofs.Baseline
import Reference.QuicPNDecode

namespace Quic.PNDecode.ARM64Fixed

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
  returnAligned : (ptr s 30).toNat % 4 = 0
  stackAligned : s.sp.toNat % 16 = 0
  codeExtent : (Quic.Baseline.Region.mk base (4 * words.length)).Valid
  truncExtent : validWord (ptr s 0)
  bitsExtent : validWord (ptr s 1)
  largestExtent : validWord (ptr s 2)
  outputExtent : validWord (ptr s 3)
  outputCode : separate base (4 * words.length) (ptr s 3) 8
  outputInputs : ∀ r : Fin 3, separate (ptr s (BitVec.ofNat 5 r.val)) 8 (ptr s 3) 8
  truncReadable : s.mem.canRead (ptr s 0) 8 = true
  bitsReadable : s.mem.canRead (ptr s 1) 8 = true
  largestReadable : s.mem.canRead (ptr s 2) 8 = true
  outputWritable : s.mem.canWrite (ptr s 3) 8 = true

def reference (s : State) : Result := decode (wordAt s 0) (wordAt s 1) (wordAt s 2)

def outputMemory (s : State) : Memory :=
  let result := match reference s with
    | .ok n => BitVec.ofNat 64 n
    | _ => 0
  s.mem.write64 (ptr s 3) result

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference s).status ∧
  (∀ r : BitVec 5, 13 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧ ambient t = ambient s

/-- The fixed trace includes three reads and one write. The addresses are ABI inputs. -/
def fixedTrace (base : Word64) (s : State) : List Event :=
  (List.range words.length).map fun offset =>
    (base + BitVec.ofNat 64 (4 * offset),
     if offset < 3 then some (ptr s (BitVec.ofNat 5 offset), 8) else none,
     if offset = words.length - 2 then some (ptr s 3, 8) else none)

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched (program base) s (fixedTrace base s) t ∧
    t.mem = outputMemory s ∧ NormalReturn s t

/-- All three input words, previous output bytes and unrelated state may differ. -/
def SamePublicInputs (base : Word64) (s t : State) : Prop :=
  Entry base s ∧ Entry base t ∧
  (∀ r : Fin 4, ptr s (BitVec.ofNat 5 r.val) = ptr t (BitVec.ofNat 5 r.val)) ∧
  ptr s 30 = ptr t 30

def PublicTrace : Prop := ∀ base s t, SamePublicInputs base s t →
  ∃ s' t' trace, Fetched (program base) s trace s' ∧ Fetched (program base) t trace t' ∧
    NormalReturn s s' ∧ NormalReturn t t'

end Quic.PNDecode.ARM64Fixed
