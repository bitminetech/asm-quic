import Proofs.QuicShellClockFlow

namespace Quic.ShellTime.Clock
open Quic.Baseline
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.ShellClock (Bytes)

structure Writer (M : Type) where
  read : M → Address → Option (BitVec 8)
  write : M → Address → BitVec 8 → M
  keep : M → M → Prop
  self : ∀ m, keep m m
  trans : ∀ m t u, keep m t → keep t u → keep m u
  frame : ∀ m x v, keep m (write m x v)
  atByte : ∀ m x v, read (write m x v) x = some v
  other : ∀ m x y v, y ≠ x → read (write m x v) y = read m y

theorem Writer.install {M} (w : Writer M) (m : M) (xs : Bytes) (loc : Nat → Address)
    (different : ∀ i < xs.length, ∀ j < xs.length, loc i = loc j → i = j) :
    ∃ t, w.keep m t ∧ (∀ i (hi : i < xs.length), w.read t (loc i) = some xs[i]) ∧
      ∀ x, (∀ i < xs.length, x ≠ loc i) → w.read t x = w.read m x := by
  induction xs generalizing loc with
  | nil => exact ⟨m,w.self m,by simp,fun x _ => rfl⟩
  | cons b xs ih =>
    obtain ⟨t,keep,installed,out⟩ := ih (fun i => loc (i+1)) (by
      intro i hi j hj eq
      exact Nat.succ.inj (different (i+1) (Nat.succ_lt_succ hi) (j+1) (Nat.succ_lt_succ hj) eq))
    refine ⟨w.write t (loc 0) b,w.trans _ _ _ keep (w.frame _ _ _),?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact w.atByte _ _ _
      | succ i =>
        rw [w.other _ _ _ _ (fun eq => Nat.succ_ne_zero i (different _ hi 0
          (Nat.zero_lt_succ _) eq))]
        exact installed i (Nat.lt_of_succ_lt_succ hi)
    · intro x away
      rw [w.other _ _ _ _ (away 0 (Nat.zero_lt_succ _))]
      exact out x (fun i hi => away (i+1) (Nat.succ_lt_succ hi))

theorem insideDest {d : Region} {n : Nat} (h : d.Valid) (fit : n ≤ d.size) :
    ∀ i < n, (Region.mk d.base n).Contains (plus d.base i) := by
  intro i hi
  have hn : (Region.mk d.base n).Valid := Nat.le_trans (Nat.add_le_add_left fit _) h
  exact offset_in hn (show inside ⟨d.base,n⟩ d.base n from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi

theorem distinctDest {d : Region} {n : Nat} (h : d.Valid) (fit : n ≤ d.size) :
    ∀ i < n, ∀ j < n, plus d.base i = plus d.base j → i = j := by
  intro i hi j hj eq
  have x := congrArg BitVec.toNat eq
  unfold plus at x
  rw [offset_nat h (d := i) (w := 1) (by omega) (by decide),
      offset_nat h (d := j) (w := 1) (by omega) (by decide)] at x
  omega

end Quic.ShellTime.Clock
