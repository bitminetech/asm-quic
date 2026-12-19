import Proofs.QuicTPReadSiteKind
import Proofs.QuicTPReadRoute

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Profile)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {wire : Wire} {i : Nat}

theorem Geometry.slotByte (g : Geometry p b) (hi : i < (window wire).length) :
    (b.scratch p).Contains (relativeAddress (b.slot p) i) := by
  rw [copy_size] at hi
  have ok := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).1
  unfold inside at ok
  unfold Region.Contains
  omega

theorem Filled.step (h : Filled p b m t wire i) (g : Geometry p b)
    (hi : i < (window wire).length)
    (store : ∀ v : Address, u v.toNat =
      if v = relativeAddress (b.slot p) i then (window wire)[i] else t v.toNat) :
    Filled p b m u wire (i+1) :=
  h.next g hi (by rw [store,if_pos rfl]) (fun v diff => by rw [store,if_neg diff])

theorem rounds {S : Type} {cpu : Engine S} {c : Children S}
    (step : Nat → List Event) (invariant : Nat → S → Prop) (limit : Nat)
    (one : ∀ i < limit, ∀ s, invariant i s →
      ∃ t, Route cpu p b c ((step i).map Observation.step) s t ∧ invariant (i+1) t)
    (n : Nat) {s : S} (h : invariant i s) (len : i+n = limit) :
    ∃ t, Route cpu p b c ((copyLog step i n).map Observation.step) s t ∧ invariant limit t := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at len
    subst i
    exact ⟨s,.block (.nil s) Scoped.empty,h⟩
  | succ n ih =>
    obtain ⟨u,r,f⟩ := one i (by omega) s h
    obtain ⟨t,rs,done⟩ := ih f (by omega)
    rw [copyLog,List.map_append]
    exact ⟨t,.append r rs,done⟩

theorem rounds_run {S : Type} {cpu : Engine S} {c : Children S}
    (step : Nat → List Event) (invariant : Nat → S → Prop) (n : Nat)
    (one : ∀ i < n, ∀ s, invariant i s →
      ∃ t, Route cpu p b c ((step i).map Observation.step) s t ∧ invariant (i+1) t)
    {s : S} (start : invariant 0 s) :
    ∃ t, Route cpu p b c ((copyLog step 0 n).map Observation.step) s t ∧ invariant n t :=
  rounds step invariant n one n start (Nat.zero_add _)

end Quic.TPRead.Registered
