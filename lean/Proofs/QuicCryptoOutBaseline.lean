import Expected.QuicCryptoOutMachine
import Proofs.QuicCryptoOutOwnership
import Proofs.QuicCryptoOutDecision
import Proofs.QuicPut24Contract

namespace Quic.CryptoOut.Registered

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


theorem Geometry.separate {b : Buffers} (g : Geometry p b) : Separate p b := by
  have alloc : (b.allocCode p).Contains b.alloc := by
    have pos : 0 < allocatorSize p := by cases p <;> decide
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
  have tls : (b.appendCode p).Contains b.append := by
    have pos : 0 < TlsAppend.prefixSize p + TlsAppend.imageLength p := by cases p <;> decide
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
  have parts := List.pairwise_cons.mp g.images_apart
  have diff : b.alloc ≠ b.append := fun eq =>
    (List.pairwise_cons.mp parts.2).1 _ List.mem_cons_self _ alloc (eq.symm ▸ tls)
  refine ⟨?_,?_,g.returns _ (by simp [Buffers.regions,Buffers.images]),?_⟩
  · intro k h
    cases k with
    | alloc => exact parts.1 _ List.mem_cons_self _ h alloc
    | append => exact parts.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ h tls
  · intro k j eq
    cases k <;> cases j
    · rfl
    · exact (diff eq).elim
    · exact (diff eq.symm).elim
    · rfl
  · intro k eq
    cases k
    · exact g.returns (b.allocCode p) (by simp [Buffers.regions,Buffers.images]) (eq ▸ alloc)
    · exact g.returns (b.appendCode p) (by simp [Buffers.regions,Buffers.images]) (eq ▸ tls)

theorem answerCapacity (x : Input) :
    (BitVec.ofNat 64 x.answer.status = 1 ↔
      TlsAppend.capacity < x.used + x.request.count ∨ room < x.queued + x.request.count) ∧
    (x.used + x.request.count ≤ TlsAppend.capacity → x.queued + x.request.count ≤ room →
      (x.payload ≠ 0 ∨ x.allocation.payload ≠ 0) → BitVec.ofNat 64 x.answer.status = 0) := by
  by_cases good : x.Enough
  · have ok := x.enough_iff.mp good
    have no : ¬ (TlsAppend.capacity < x.used + x.request.count ∨ room < x.queued + x.request.count) := by omega
    rw [Input.answer_cases,if_pos ok]
    by_cases empty : x.payload = 0
    · rw [if_pos empty]
      by_cases fail : x.allocation.payload = 0
      · rw [if_pos fail]
        simp only [no,empty,fail,ne_eq,not_true_eq_false,or_self,false_implies,implies_true,and_true]
        decide
      · rw [if_neg fail]
        simp only [no]
        exact ⟨by decide,fun _ _ _ => rfl⟩
    · rw [if_neg empty]
      simp only [no]
      exact ⟨by decide,fun _ _ _ => rfl⟩
  · rw [x.reject good]
    have h := mt x.enough_iff.mpr good
    exact ⟨⟨fun _ => by omega,fun _ => rfl⟩,fun a b _ => (h ⟨a,b⟩).elim⟩

theorem independent (ref : Across m (Result m)) : Independent m := by
  intro l a t l' d u e f r s eq
  have x := ref l a t e r
  have y := ref l' d u f s
  refine ⟨by rw [x.status,y.status,eq],?_⟩
  intro i hi
  rw [x.state i hi,eq,y.state i (by rwa [← eq])]

theorem implements (det : Deterministic m.cpu) (entry : Entry m)
    (total : ∀ l a, m.loaded l a → ∃ t es, Completed m a t es)
    (paired : ∀ l a l' d, m.loaded l a → m.loaded l' d →
      m.buffers a = m.buffers d → Public (m.input a) (m.input d) →
      ∃ t u es, Completed m a t es ∧ Completed m d u es) :
    Equal (requirements m) := by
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
  have status : Across m (fun a t => m.status t = BitVec.ofNat 64 (m.input a).answer.status) :=
    fun l a t e r => (ref l a t e r).status
  have cap : Capacity m := by
    intro l a t e r
    dsimp only
    rw [status l a t e r]
    exact answerCapacity _
  have keeps : NoRelease m := by
    intro l a t e r
    obtain ⟨geo,h⟩ := entry l a e
    have sz : (m.buffers a).state.toNat + (m.buffers a).extent ≤ 2^64 := geo.state
    exact ⟨ref l a t e r,Input.retains _ (by rw [←h.extent];omega)⟩
  have frame : Preserved m := fun l a t e r => (every l a t e r).choose_spec.preserve
  have abi : Across m m.abi := fun l a t e r => (every l a t e r).choose_spec.abi
  have covers : Covers m := by
    intro l a t e r
    obtain ⟨es, c⟩ := every l a t e r
    exact ⟨es, c.route, c.bound⟩
  have obs {α : Type} (f : List Observation → α) : ObservationAgrees m f := by
    intro l a t l' d u e e' r r' b pub
    obtain ⟨v,w,es,c,z⟩ := paired l a l' d e e' b pub
    exact ⟨es,es,(checked _ _ _ _ _ e r c).route,(checked _ _ _ _ _ e' r' z).route,rfl⟩
  have rollback : Rollback m := by
    intro l a t e r bad i hi
    have h := (entry l a e).2
    have nz : (m.input a).answer.status ≠ 0 := fun eq => bad (by rw [status l a t e r,eq];rfl)
    have same : (m.input a).answer.state = (m.input a).arena :=
      Quic.CryptoOut.rollback _ _ _ nz
    rw [(ref l a t e r).state i (by rwa [← h.extent]),same]
    exact (h.state i hi).symm
  have interaction := And.intro covers (And.intro ref rollback)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, cap, ref, independent ref, rollback, ⟨ref, rollback⟩, footprint,
    ⟨ref, frame, keeps⟩, ⟨progress, interaction⟩, interaction, interaction, keeps,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.CryptoOut.Registered
