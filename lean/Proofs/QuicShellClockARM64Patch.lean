import Proofs.QuicShellClockARM64Exit

import Proofs.QuicShellClockPatch

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

@[simp] theorem writable_write32 (m : Memory) (a q : Word) (v : BitVec 32) (n : Nat) :
    (m.write32 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write32, allPerm_write8]

@[simp] theorem writable_write64 (m : Memory) (a q v : Word) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

private theorem lazy_write8 (m : Memory) (a q : Word) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 a v).isLazyFree q = false := by
  by_cases eq : q = a
  · subst q
    unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem nonLazy_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 a v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at ⊢ h
      exact ⟨lazy_write8 m a q v h.1, ih _ h.2⟩

private theorem readable_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at ⊢ h
  exact ⟨h.1, nonLazy_write8 _ _ _ _ _ h.2⟩

def writer : Clock.Writer Memory where
  read m x := some (m.read8 x)
  write := Memory.write8
  keep m t := (∀ x, t.perm x = m.perm x) ∧
    ∀ x n, m.canRead x n = true → t.canRead x n = true
  self _ := ⟨fun _ => rfl,fun _ _ h => h⟩
  trans _ _ _ h k := ⟨fun x => (k.1 x).trans (h.1 x),fun x n r => k.2 x n (h.2 x n r)⟩
  frame m x v := ⟨fun q => perm_write8 m x q v,fun q n => readable_write8 m x q v n⟩
  atByte m x v := by simp [Memory.read8, Memory.write8]
  other m x y v h := by simp [Memory.read8, Memory.write8, h]

theorem installBytes (m : Memory) (d : Region) (xs : ShellClock.Bytes) (h : d.Valid)
    (fit : xs.length ≤ d.size) :
    ∃ t, MemoryFrame (Clock.touched d (.delivered xs)) m t ∧
      ∀ i (hi : i < xs.length), t.read8 (plus d.base i) = xs[i] := by
  obtain ⟨t,keep,value,out⟩ := writer.install m xs (plus d.base) (Clock.distinctDest h fit)
  have frame : ∀ x, ¬ Clock.touched d (.delivered xs) x → t.read8 x = m.read8 x := by
    intro x away
    exact Option.some.inj (out x (fun i hi eq => away (eq.symm ▸ Clock.insideDest h fit i hi)))
  exact ⟨t,⟨frame,keep.1,keep.2⟩,fun i hi => Option.some.inj (value i hi)⟩

end Quic.ShellTime.ARM64
