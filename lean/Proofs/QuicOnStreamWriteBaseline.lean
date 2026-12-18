import Expected.QuicOnStreamWriteMachine
import Proofs.QuicOnStreamWritePublic
import Proofs.QuicOnStreamWriteGeometry
import Proofs.QuicPut24Contract

namespace Quic.OnStreamWrite.Registered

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

attribute [local irreducible] Input.Result

theorem independent (ref : Across m (Result m)) : Independent m := by
  intro l a t l' d u e f r s eq
  have x := ref l a t e r
  have y := ref l' d u f s
  refine ⟨x.status.trans y.status.symm,?_⟩
  obtain ⟨out,h,agree⟩ := x.state
  obtain ⟨other,k,matchOther⟩ := y.state
  have same := result_unique h (Eq.mpr (congrArg (fun x => Input.Result x other) eq) k)
  subst other
  intro j hj
  exact (agree j hj).trans (matchOther j (by rw [← eq];exact hj)).symm

theorem implements
    (plan : A → List Observation → Prop)
    (det : Deterministic m.cpu)
    (entry : Entry m)
    (total : ∀ l a, m.loaded l a → ∃ t es, Completed m a t es ∧ plan a es)
    (paired : ∀ l a es l' d fs, m.loaded l a → m.loaded l' d →
      plan a es → plan d fs →
      m.buffers a = m.buffers d → Public (m.input a) (m.input d) → es = fs) :
    Equal (requirements m) := by
  have terminates : Terminates m := by
    intro l a e
    obtain ⟨t, es, c,_⟩ := total l a e
    exact ⟨t, (c.route.complete (entry l a e).1.separate det c.stop).1⟩
  have every : Across m fun a t => ∃ es, Completed m a t es ∧ plan a es := by
    intro l a t e r
    obtain ⟨u, es, c,pl⟩ := total l a e
    have same := (c.route.complete (entry l a e).1.separate det c.stop).2 t r
    exact ⟨es, same ▸ c,pl⟩
  have ref : Across m (Result m) := fun l a t e r => (every l a t e r).choose_spec.1.result
  have status : Across m fun a t => m.status t = OnStreamWrite.status :=
    fun l a t e r => (ref l a t e r).status
  have distinct : Distinct m := by
    intro l a t e _ nz
    obtain ⟨_,own⟩ := (entry l a e).2.valid.owner nz
    exact own.exclusive
  have frame : Preserved m := fun l a t e r => (every l a t e r).choose_spec.1.preserve
  have abi : Across m m.abi := fun l a t e r => (every l a t e r).choose_spec.1.abi
  have covers : Covers m := by
    intro l a t e r
    obtain ⟨es, c,_⟩ := every l a t e r
    exact ⟨es, c.route, c.bound⟩
  have obs {α : Type} (f : List Observation → α) : ObservationAgrees m f := by
    intro l a t l' d u e e' r r' b pub
    obtain ⟨es, ca,pa⟩ := every l a t e r
    obtain ⟨fs, cd,pd⟩ := every l' d u e' r'
    exact ⟨es, fs, ca.route, cd.route, congrArg f (paired l a es l' d fs e e' pa pd b pub)⟩
  have rollback : Rollback m := by
    intro l a t e r bad
    exact (bad (status l a t e r)).elim
  have interaction := And.intro covers (And.intro ref rollback)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, status, ref, independent ref, rollback, ⟨ref, rollback⟩, footprint,
    ⟨ref, frame, distinct⟩, ⟨progress, interaction⟩, interaction, interaction, distinct,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.OnStreamWrite.Registered
