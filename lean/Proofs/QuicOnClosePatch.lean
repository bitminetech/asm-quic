import Proofs.QuicOnClosePlace

namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte)
variable {p : Profile} {c : Data p} {xs : List Store}
set_option maxHeartbeats 1800000

theorem uniqueValue {a b : Store} (ha : a ∈ xs) (hb : b ∈ xs)
    (unique : (xs.map Prod.fst).Nodup) (base : a.1 = b.1) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp ha with rfl|ma
    · rcases List.mem_cons.mp hb with rfl|mb
      · rfl
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,mb,base.symm⟩))
    · rcases List.mem_cons.mp hb with rfl|mb
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,ma,base⟩))
      · exact ih ma mb unique.2

theorem Plan.same (h : Loans c) (yes : c.active) (plan : Plan c xs) {a b : Store}
    (ha : a ∈ changes c) (hb : b ∈ xs) (base : a.1 = b.1) : a = b := by
  rcases plan.only b hb with hit|hit
  · exact uniqueValue ha hit (unique yes) base
  · have ram := (slotFit c yes.1).1.sub (slotByte yes ha 0 (by decide))
    rw [base] at ram
    exact False.elim (h.deepData.2 _ (h.closeIn.sub (hit.byte h 0 (by decide))) ram)

structure Writes (c : Data p) (M : Type) where
  read : M → Address → Option (BitVec 8)
  patch : M → Store → M
  writes : ∀ m x, Allows c x.1 → ∀ i < 8,
    read (patch m x) (atByte x.1 i) = some ((x.2 >>> (8*i)).setWidth 8)
  other : ∀ m x, Allows c x.1 → ∀ a, (∀ i < 8, atByte x.1 i ≠ a) →
    read (patch m x) a = read m a

namespace Writes
variable {M : Type} (w : Writes c M)

theorem outside (m : M) (a : Address) (ok : ∀ x ∈ xs, Allows c x.1)
    (miss : ∀ x ∈ xs, ∀ i < 8, atByte x.1 i ≠ a) :
    w.read (xs.foldl w.patch m) a = w.read m a := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    exact (ih _ (fun _ e => ok _ (List.mem_cons_of_mem _ e))
      (fun _ e => miss _ (List.mem_cons_of_mem _ e))).trans
      (w.other _ _ (ok _ (by simp)) _ (miss _ (by simp)))

theorem exactBytes (h : Loans c) (yes : c.active) (plan : Plan c xs) (m : M) :
    Exact c (w.read (xs.foldl w.patch m)) := by
  intro a v mem i hi
  let value := some ((v >>> (8*i)).setWidth 8)
  have target : Allows c a := .inl ⟨v,mem⟩
  have aux (tail : List Store) (sub : ∀ x ∈ tail, x ∈ xs) (state : M)
      (ready : (a,v) ∈ tail ∨ w.read state (atByte a i) = value) :
      w.read (tail.foldl w.patch state) (atByte a i) = value := by
    induction tail generalizing state with
    | nil => exact ready.resolve_left (by simp)
    | cons x tail ih =>
      have hx := sub x (by simp)
      have ok := plan.permits x hx
      apply ih (fun _ hit => sub _ (List.mem_cons_of_mem x hit))
      by_cases eq : a = x.1
      · have hit := plan.same h yes mem hx eq
        subst x
        exact .inr (w.writes state _ target i hi)
      · rw [w.other state x ok _ (by
          intro j hj bad
          exact eq (sameBase (target.ext h yes) (ok.ext h yes) hi hj bad.symm))]
        exact ready.imp_left (fun hmem => (List.mem_cons.mp hmem).resolve_left
          (fun hit => eq (congrArg Prod.fst hit)))
  exact aux xs (fun _ hit => hit) m (.inl (plan.all _ mem))

end Writes
end Quic.OnClose
