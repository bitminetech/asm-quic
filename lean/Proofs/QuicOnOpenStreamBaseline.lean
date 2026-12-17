import Expected.QuicOnOpenStreamMachine
import Proofs.QuicOnOpenStreamResults
import Proofs.QuicOnOpenStreamGeometry
import Proofs.QuicPut24Contract

namespace Quic.OnOpenStream.Registered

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

theorem resultRollback (entry : Entry m) (ref : Across m (Result m)) : Rollback m := by
  intro l a t e run bad
  have input := (entry l a e).2
  have done := ref l a t e run
  have fail := rollback (x := m.input a) (fun ok => bad (done.status.trans ok))
  have same := done.state
  unfold Input.ArenaAfter at same
  rw [fail.1] at same
  constructor
  · intro i hi
    exact (same i (input.extent ▸ hi)).trans (input.state i hi).symm
  · intro i hi
    have value := done.list i (input.capacity ▸ hi)
    rw [fail.2.2] at value
    exact value.trans (input.actions i hi).symm

theorem independent (ref : Across m (Result m)) : Independent m := by
  intro l a t l' d u e f r s eq
  have x := ref l a t e r
  have y := ref l' d u f s
  refine ⟨x.status.trans ((congrArg Input.status eq).trans y.status.symm), ?_, ?_⟩
  · exact unique x.state (eq.symm ▸ y.state)
  · intro i hi
    rw [x.list i hi, y.list i (eq ▸ hi), eq]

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
  have status : Across m fun a t => m.status t = (m.input a).status :=
    fun l a t e r => (ref l a t e r).status
  have cap : Across m fun a t => (m.status t = 0 ↔ (m.input a).Sufficient) := by
    intro l a t e r
    rw [status l a t e r, status_eq]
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
  have rollback := resultRollback entry ref
  have interaction := And.intro covers (And.intro ref rollback)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, cap, ref, independent ref, rollback, ⟨ref, rollback⟩, footprint,
    ⟨footprint, interaction⟩, ⟨progress, interaction⟩, interaction, interaction, interaction,
    interaction, interaction, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.OnOpenStream.Registered
