import Expected.QuicFrameCloseMachine
import Proofs.QuicFrameCloseRelocation
import Proofs.QuicFrameCloseGeometry
import Proofs.QuicPut24Contract

namespace Quic.FrameClose.Registered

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
  bound : cost es ≤ 512

theorem View.connection {b : Buffers} {x y : HeapAlloc.Bytes}
    (h : View b x y) (g : Geometry p b) :
    ∀ j < 2520, view x b.state j = view y b.state j := by
  intro j hj
  have hit := HeapAlloc.Registered.offset_in g.state (coversBase b.state 2520) hj
  have pos := HeapAlloc.Registered.offset_nat g.state (d := j) (w := 1) hj (by decide)
  change (b.state + BitVec.ofNat 64 j).toNat = b.state.toNat + j at pos
  unfold view
  rw [← pos]
  exact h _ (.inr hit)

theorem independent (entry : Entry m) (ref : Across m (Result m)) : Independent m := by
  intro l a t l' d u e f r s eq
  have left := ref l a t e r
  have right := ref l' d u f s
  have g := (entry l a e).1
  have k := (entry l' d f).1
  refine ⟨left.status.trans ((congrArg Prod.fst (eq.result g k)).trans right.status.symm),?_⟩
  intro i lt
  exact (left.state i lt).trans ((eq.final g k i lt).trans (right.state i lt).symm)

theorem rollbackState {b : Buffers} {x : HeapAlloc.Bytes} (err : (outcome b x).1 ≠ 0) :
    after b x = x := by
  cases ok : peerCode b.app (packetBytes b x) with
  | none => exact afterRefused ok
  | some code => exact (err (succeeds ok)).elim

theorem implements
    (plan : A → List Observation → Prop)
    (det : Deterministic m.cpu)
    (entry : Entry m)
    (total : ∀ l a, m.loaded l a → ∃ t es, Completed m a t es ∧ plan a es)
    (paired : ∀ l a es l' d fs, m.loaded l a → m.loaded l' d →
      plan a es → plan d fs →
      m.buffers a = m.buffers d → Public p (m.buffers a) (startBytes m a) (startBytes m d) → es = fs) :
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
  have status : Across m (Status m) := fun l a t e r => (ref l a t e r).status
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
    have code := status l a t e r
    unfold Status at code
    rw [code] at bad
    intro i hi
    have eq := (ref l a t e r).state i hi
    rw [rollbackState bad] at eq
    exact eq
  have interaction := And.intro covers (And.intro ref rollback)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, status, ref, independent entry ref, rollback, ⟨ref, rollback⟩, footprint,
    ⟨ref, frame, covers⟩, ⟨progress, interaction⟩, interaction, interaction, interaction,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.FrameClose.Registered
