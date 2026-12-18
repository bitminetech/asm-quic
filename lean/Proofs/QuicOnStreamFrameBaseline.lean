import Proofs.QuicOnStreamFrameAnswers
import Expected.QuicOnStreamFrameMachine
import Proofs.QuicOnStreamFrameIndependence
import Proofs.QuicOnStreamFrameGeometry
import Proofs.QuicPut24Contract

namespace Quic.OnStreamFrame.Registered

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

open Quic.HeapAlloc (Bytes readLE)
open Quic.PeerStream.Registered (Agree SameOutcome)

theorem independent (ref : Across m (Report m)) : Independent m := by
  intro l a t l' d u e f r s eq
  have left := ref l a t e r
  have right := ref l' d u f s
  obtain ⟨same,error,state⟩ := sameResult (m.input a) (m.input d) (m.owned a) (m.owned d)
    eq
  refine ⟨left.status.trans right.status.symm,?_,?_,?_⟩
  · exact Agree.trans left.state (Agree.trans state fun i hi => (right.state i (by rw [← eq.extent]; exact hi)).symm)
  · rw [left.error,right.error,error]
  · rw [left.offset,right.offset,same]

theorem implements
    (history : A → List SegmentAdd.Move → List Observation)
    (det : Deterministic m.cpu)
    (entry : Entry m)
    (total : ∀ l a, m.loaded l a → ∀ ms, Scheduled (m.owned a) ms →
      ∃ t, Completed m a t (history a ms))
    (paired : ∀ l a l' d, m.loaded l a → m.loaded l' d →
      Public p (m.owned a) (m.owned d) →
      ∃ ms, Scheduled (m.owned a) ms ∧ Scheduled (m.owned d) ms ∧ history a ms = history d ms) :
    Equal (requirements m) := by
  have run (l : Load p) (a : A) (e : m.loaded l a) : ∃ t es, Completed m a t es := by
    obtain ⟨ms,plan⟩ := schedule (m.owned a) (entry l a e).1
    obtain ⟨t,c⟩ := total l a e ms plan
    exact ⟨t,_,c⟩
  have terminates : Terminates m := by
    intro l a e
    obtain ⟨t,es,c⟩ := run l a e
    exact ⟨t, (c.route.complete (entry l a e).1.separate det c.stop).1⟩
  have every : Across m fun a t => ∃ es, Completed m a t es := by
    intro l a t e r
    obtain ⟨u,es,c⟩ := run l a e
    have same := (c.route.complete (entry l a e).1.separate det c.stop).2 t r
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
    obtain ⟨ms,pa,pd,same⟩ := paired l a l' d e e' pub
    obtain ⟨x,ca⟩ := total l a e ms pa
    obtain ⟨y,cd⟩ := total l' d e' ms pd
    have left := (ca.route.complete (entry l a e).1.separate det ca.stop).2 t r
    have right := (cd.route.complete (entry l' d e').1.separate det cd.stop).2 u r'
    exact ⟨history a ms,history d ms,left ▸ ca.route,right ▸ cd.route,congrArg f same⟩
  have rollback : Rollback m := by
    intro l a t e r bad
    exact (bad (status l a t e r)).elim
  have interaction := And.intro covers (And.intro ref rollback)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, status, ref, independent ref, rollback, ⟨ref, rollback⟩, footprint,
    ⟨ref, frame, covers⟩, ⟨progress, interaction⟩, interaction, interaction, interaction,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.OnStreamFrame.Registered
