import Expected.QuicFrameStreamMachine
import Proofs.QuicFrameStreamIndependence
import Proofs.QuicFrameStreamGeometry
import Proofs.QuicPut24Contract

namespace Quic.FrameStream.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile direct_target_after_slide)

variable {p : Profile} {A S : Type} {m : Machine p A S} {a : A} {t : S}

structure Completed (m : Machine p A S) (a : A) (t : S) (es : List Observation) : Prop where
  route : Checked m a t es
  stop : m.cpu.pc t = some (m.buffers a).ret
  result : Report m a t
  preserve : ∀ v : Address, untouched p (m.buffers a) v →
    m.memory a t v.toNat = m.memory a (m.initial a) v.toNat
  abi : m.abi a t
  bound : cost es ≤ budget m a
  ready : Ready (m.owned a)

theorem implements
    (det : Deterministic m.cpu)
    (entry : Entry m)
    (total : ∀ l a, m.loaded l a → ∃ t es, Completed m a t es)
    (paired : ∀ l a l' d, m.loaded l a → m.loaded l' d → Public p (m.owned a) (m.owned d) →
      ∃ t u es, Completed m a t es ∧ Completed m d u es) :
    Equal (requirements m) := by
  have terminates : Terminates m := by
    intro l a e
    obtain ⟨t,es,c⟩ := total l a e
    exact ⟨t, (c.route.complete (entry l a e).separate det c.stop).1⟩
  have every : Across m fun a t => ∃ es, Completed m a t es := by
    intro l a t e r
    obtain ⟨u,es,c⟩ := total l a e
    have same := (c.route.complete (entry l a e).separate det c.stop).2 t r
    exact ⟨es,same ▸ c⟩
  have ref : Across m (Report m) := fun l a t e r => (every l a t e r).choose_spec.result
  have status : Across m (Status m) := fun l a t e r => (ref l a t e r).status
  have frame : Preserved m := fun l a t e r => (every l a t e r).choose_spec.preserve
  have abi : Across m m.abi := fun l a t e r => (every l a t e r).choose_spec.abi
  have covers : Covers m := by
    intro l a t e r
    obtain ⟨es,c⟩ := every l a t e r
    exact ⟨es, c.route, c.bound⟩
  have obs {α : Type} (f : List Observation → α) : ObservationAgrees m f := by
    intro l a t l' d u e e' r r' pub
    obtain ⟨x,y,es,ca,cd⟩ := paired l a l' d e e' pub
    have left := (ca.route.complete (entry l a e).separate det ca.stop).2 t r
    have right := (cd.route.complete (entry l' d e').separate det cd.stop).2 u r'
    exact ⟨es,es,left ▸ ca.route,right ▸ cd.route,rfl⟩
  have independent : Independent m := by
    intro l a t l' d u e f r s eq
    obtain ⟨_,left⟩ := every l a t e r
    obtain ⟨_,right⟩ := every l' d u f s
    obtain ⟨st,err,next,arena⟩ := sameResult (entry l a e) (entry l' d f) eq left.ready right.ready
    have same : m.status t = m.status u :=
      left.result.status.trans ((congrArg (BitVec.ofNat 64) st).trans right.result.status.symm)
    refine ⟨same,?_,?_⟩
    · intro i hi
      exact (left.result.state i hi).trans ((arena i hi).trans
        (right.result.state i (by rw [← eq.extent]; exact hi)).symm)
    · intro ok
      obtain ⟨a1,a2⟩ := left.result.published ok
      obtain ⟨d1,d2⟩ := right.result.published (same.symm.trans ok)
      exact ⟨a1.trans ((congrArg (BitVec.ofNat 64) err).trans d1.symm),
        a2.trans ((congrArg (BitVec.ofNat 64) next).trans d2.symm)⟩
  have undo : Rollback m := by
    intro l a t e r bad
    exact rollback (ref l a t e r).state (fun h => bad ((status l a t e r).trans h))
  have interaction := And.intro covers (And.intro ref undo)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, status, ref, independent, undo, ⟨ref, undo⟩, footprint,
    ⟨ref, frame, covers⟩, ⟨progress, interaction⟩, interaction, interaction, interaction,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨undo, interaction⟩,
    interaction, interaction⟩

end Quic.FrameStream.Registered
