import Expected.QuicOnMaxStreamDataMachine
import Proofs.QuicOnMaxStreamDataCredit
import Proofs.QuicOnMaxStreamDataGeometry
import Proofs.QuicPut24Contract

namespace Quic.OnMaxStreamData.Registered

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
  bound : cost es ≤ PeerStream.Registered.loopBudget (m.input a).peer.layout 0 + 9*(m.input a).peer.layout.count + 240

open Quic.HeapAlloc (Bytes readLE)
open Quic.PeerStream.Registered (Agree SameOutcome)

theorem sameReference {b d : Buffers} {x y : Bytes} (a : Resources b x) (r : Resources d y)
    (ext : b.extent = d.extent) (arena : Agree b.extent (view x b.state) (view y d.state))
    (req : Agree 24 (view x b.request) (view y d.request)) :
    SameOutcome b.extent (expected a) (expected r) := by
  have same : SameOutcome b.extent (resolved a) (resolved r) :=
    PeerStream.Registered.sameReference a.peer r.peer ext arena (fun i hi => req i (by omega))
  have q : readLE x (b.request.toNat + 16) 8 = readLE y (d.request.toNat + 16) 8 := by
    apply StreamDropRx.readLE_agree
    intro j hj
    simpa only [view,Nat.add_assoc] using req (16+j) (by omega)
  rw [a.value,r.value] at q
  change SameOutcome b.extent (increase (resolved a) a.maximum) (increase (resolved r) r.maximum)
  refine ⟨(unchanged _ _).1.trans (same.error.trans (unchanged _ _).1.symm),
    (unchanged _ _).2.trans (same.offset.trans (unchanged _ _).2.symm),?_⟩
  unfold increase
  rw [← same.offset]
  split
  · exact same.arena
  next nz =>
    have bounds := selected_bounds a nz
    have eq : credit (resolved a) a.maximum = credit (resolved r) r.maximum := by
      unfold credit
      rw [← same.offset,q,same.arena.read (k := (resolved a).offset + 120) (w := 8) (by omega)]
    dsimp only
    rw [eq]
    exact same.arena.write _

theorem validActual {b : Buffers} {x y : Bytes} (r : Resources b x)
    (same : Agree b.extent y (expected r).arena) :
    PeerStream.Registered.ValidDirectory r.peer y := by
  obtain ⟨added,header,distinct,links,count,limit,size⟩ := creditDirectory r.peer r.maximum
  have d : PeerStream.Directory r.peer.layout b.extent (expected r).arena (added ++ r.peer.members) :=
    ⟨r.peer.input.bounds,header,distinct,links⟩
  have chain := same.directory d
  refine ⟨added,chain.header,distinct,chain.chain,?_,?_,size⟩
  · rw [same.read (PeerStream.Registered.countRoom r.peer)]
    exact count
  · rw [same.read (PeerStream.Registered.countRoom r.peer)]
    exact limit

theorem independent (ref : Across m (Result m)) : Independent m := by
  intro l a t l' d u e f r s eq
  have left := ref l a t e r
  have right := ref l' d u f s
  have same := sameReference (m.input a) (m.input d) eq.extent eq.state eq.request
  refine ⟨left.status.trans right.status.symm,?_,?_,?_⟩
  · intro i hi
    exact (left.state i hi).trans ((same.arena i hi).trans (right.state i (eq.extent ▸ hi)).symm)
  · rw [left.error,right.error,same.error]
  · rw [left.offset,right.offset,same.offset]

theorem implements
    (plan : A → List Observation → Prop)
    (det : Deterministic m.cpu)
    (entry : Entry m)
    (total : ∀ l a, m.loaded l a → ∃ t es, Completed m a t es ∧ plan a es)
    (paired : ∀ l a es l' d fs, m.loaded l a → m.loaded l' d →
      plan a es → plan d fs →
      Public (m.input a) (m.input d) → es = fs) :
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
    intro l a t l' d u e e' r r' pub
    obtain ⟨es, ca,pa⟩ := every l a t e r
    obtain ⟨fs, cd,pd⟩ := every l' d u e' r'
    exact ⟨es, fs, ca.route, cd.route, congrArg f (paired l a es l' d fs e e' pa pd pub)⟩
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

end Quic.OnMaxStreamData.Registered
