import Expected.QuicSegmentAddMachine
import Proofs.QuicSegmentAddRetain
import Proofs.QuicSegmentAddGeometry
import Proofs.QuicPut24Contract

namespace Quic.SegmentAdd.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile direct_target_after_slide)

variable {p : Profile} {A S : Type} {m : Machine p A S} {a : A} {t : S}

structure Completed (m : Machine p A S) (a : A) (t : S) (es : List Observation) : Prop where
  route : Checked m a t es
  stop : m.cpu.pc t = some (m.buffers a).ret
  result : Result m a t
  preserve : ∀ v : Address, untouched p (m.buffers a) v →
    m.memory a t v.toNat = m.memory a (m.initial a) v.toNat
  abi : m.abi a t
  bound : cost es ≤ fuel (m.input a)

open Quic.HeapFree.Registered (Event)

theorem cost_append (es fs : List Observation) : cost (es ++ fs) = cost es + cost fs := by
  simp [cost]

theorem cost_one (e : Observation) : cost [e] = e.cost := by simp [cost]

theorem cost_nil : cost [] = 0 := rfl

theorem cost_steps (es : List Event) : cost (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,← List.singleton_append,cost_append,cost_one,ih,List.length_cons]
    exact Nat.add_comm _ _

theorem independent (ref : Across m (Result m)) : Independent m := by
  intro l a t l' d u e f r s eq
  have x := ref l a t e r
  have y := ref l' d u f s
  refine ⟨x.status.trans y.status.symm,?_,?_⟩
  · intro i hi
    rw [x.state i hi,eq,y.state i (by rwa [← eq])]
  · intro i hi
    rw [x.error i hi,eq,y.error i hi]

/-- A plan is constructed on the original bytes. The ISA implementation
must realize every such plan from its arbitrary permitted initial state. -/
theorem implements
    (trace : Buffers → Request → List Move → List Observation)
    (det : Deterministic m.cpu)
    (entry : Entry m)
    (execute : ∀ l a ms, m.loaded l a → Plan (m.input a) ms →
      ∃ t, Completed m a t (trace (m.buffers a) (m.input a).request ms)) :
    Equal (requirements m) := by
  have total (l) (a) (e : m.loaded l a) : ∃ t es, Completed m a t es := by
    obtain ⟨geo,h⟩ := entry l a e
    obtain ⟨v⟩ := h.valid
    obtain ⟨ms,plan⟩ := v.plan (h.fits geo)
    obtain ⟨t,c⟩ := execute l a ms e plan
    exact ⟨t,_,c⟩
  have terminates : Terminates m := by
    intro l a e
    obtain ⟨t,es,c⟩ := total l a e
    exact ⟨t,(c.route.complete (entry l a e).1.separate det c.stop).1⟩
  have checked (l a t es u) (e : m.loaded l a) (r : Returned m a t)
      (c : Completed m a u es) : Completed m a t es :=
    (c.route.complete (entry l a e).1.separate det c.stop).2 t r ▸ c
  have every : Across m fun a t => ∃ es, Completed m a t es := by
    intro l a t e r
    obtain ⟨u,es,c⟩ := total l a e
    exact ⟨_,checked l a t es u e r c⟩
  have ref : Across m (Result m) := fun l a t e r => (every l a t e r).choose_spec.result
  have status : Across m fun a t => m.status t = SegmentAdd.status :=
    fun l a t e r => (ref l a t e r).status
  have buffered : Buffered m := by
    intro l a t e r n mem i lo hi
    obtain ⟨geo,h⟩ := entry l a e
    obtain ⟨v⟩ := h.valid
    obtain ⟨bound,kept⟩ := v.buffered (h.fits geo) mem lo hi
    exact ((ref l a t e r).state i bound).trans kept
  have keeps : NoRelease m := by
    intro l a t e r
    obtain ⟨geo,h⟩ := entry l a e
    exact ⟨ref l a t e r,retainedHeap _ (h.fits geo)⟩
  have frame : Preserved m := fun l a t e r => (every l a t e r).choose_spec.preserve
  have abi : Across m m.abi := fun l a t e r => (every l a t e r).choose_spec.abi
  have covers : Covers m := by
    intro l a t e r
    obtain ⟨es, c⟩ := every l a t e r
    exact ⟨es, c.route, c.bound⟩
  have obs {α : Type} (f : List Observation → α) : ObservationAgrees m f := by
    intro l a t l' d u e e' r r' b pub
    obtain ⟨g,h⟩ := entry l a e
    obtain ⟨k,j⟩ := entry l' d e'
    obtain ⟨ms,pa,pd⟩ := pub.common (h.fits g) (j.fits k)
    obtain ⟨v,c⟩ := execute l a ms e pa
    obtain ⟨w,z⟩ := execute l' d ms e' pd
    exact ⟨_,_,(checked _ _ _ _ _ e r c).route,(checked _ _ _ _ _ e' r' z).route,
      by rw [b,pub.request]⟩
  have rollback : Rollback m := by
    intro l a t e r bad
    exact (bad (status l a t e r)).elim
  have interaction := And.intro covers (And.intro ref rollback)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, status, ref, independent ref, rollback, ⟨ref, rollback⟩, footprint,
    ⟨ref, frame, buffered⟩, ⟨progress, interaction⟩, interaction, interaction, keeps,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.SegmentAdd.Registered
