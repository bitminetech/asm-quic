import Proofs.QuicStreamLostGeometry

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {p : Profile}

def Public.result (k : Public) :=
  if k.needed then
    match (RangesAdd.plan k.entries k.range).2 with
    | some op => op.apply k.entries
    | none => k.entries
  else k.entries

theorem Data.result (d : Data p) :
    active d.output (d.b.state.toNat+128) = d.key.result ∧
    d.key.result.length ≤ 4 ∧ wellFormed d.key.result := by
  have same := StreamLost.markSame d.m d.b.state.toNat d.s d.q
  have len := RangesAdd.active_length d.m (d.b.state.toNat+128)
  have plain := And.intro (same.entries d.small)
    (And.intro (Nat.le_trans (Nat.le_of_eq len) d.small) d.ordered)
  unfold Data.output Public.result update
  change (active _ _ = (if insert d.s d.q then _ else _) ∧ _)
  by_cases need : insert d.s d.q = true
  · have needed : d.key.needed = true := need
    simp only [need,needed,if_true]
    have sound := RangesAdd.plan_sound d.key.entries d.key.range
    change active (match (RangesAdd.plan d.key.entries d.key.range).2 with
      | none => _
      | some op => op.byteAfter _ _ _) _ = _ ∧ _
    generalize h : RangesAdd.plan d.key.entries d.key.range = result at sound ⊢
    obtain ⟨code,op⟩ := result
    cases op with
    | none => exact plain
    | some op =>
      have chosen : (RangesAdd.plan d.key.entries d.key.range).2 = some op := by rw [h]
      obtain ⟨_,_,order,past,_,fits⟩ := sound
      change d.key.entries.length + op.first + 1 - op.past ≤ 4 at fits
      have eq : count (StreamLost.mark d.m d.b.state.toNat d.s d.q) (d.b.state.toNat+128) =
          d.key.entries.length := same.countEq.trans len.symm
      refine ⟨?_,?_,RangesAdd.plan_approved_ordered _ _ _ d.ordered chosen⟩
      · dsimp only
        rw [← same.countEq, RangesAdd.active_splice _ _ op order (by rw [eq];exact past)
          (by rw [eq];omega),same.entries d.small]
        rfl
      · exact Nat.le_trans (Nat.le_of_eq (RangesAdd.splice_count op d.key.entries order past)) fits
  · have needed : ¬ d.key.needed = true := need
    simp only [if_neg need,if_neg needed]
    exact plain

theorem Data.realizes (d : Data p) {n : ByteMemory}
    (bytes : ∀ a, d.outside a → n a = d.output a) :
    count n (d.b.state.toNat+128) ≤ 4 ∧ wellFormed (active n (d.b.state.toNat+128)) ∧
      active n (d.b.state.toNat+128) = d.key.result := by
  have same : StreamLost.SameList n d.output (d.b.state.toNat+128) :=
    fun _ lo hi => bytes _ (d.outsideSlot (by omega) (by omega))
  have small : count d.output (d.b.state.toNat+128) ≤ 4 := by
    rw [← RangesAdd.active_length,d.result.1]
    exact d.result.2.1
  rw [same.countEq,same.entries small,d.result.1]
  exact ⟨small,d.result.2.2,rfl⟩

theorem Nested.unique {f : RangesAdd.Registered.Model p}
    (child : Quic.Baseline.Equal (RangesAdd.Registered.requirements f))
    {k : Public} {es fs : List Obs} (x : Nested f k es) (y : Nested f k fs) : es = fs := by
  unfold Nested at x y
  split at x
  next yes =>
    rw [if_pos yes] at y
    obtain ⟨l,c,t,inC,lc,qc,ec,runC,doneC⟩ := x
    obtain ⟨r,d,u,inD,ld,qd,ed,runD,doneD⟩ := y
    have paired : RangesAdd.Registered.Paired f fun _ _ a _ _ b _ => a = b :=
      child.publicControlAndAddresses
    refine paired l r c d es fs t u inC inD (lc.trans ld.symm) ?_ runC runD doneC doneD
    rw [lc]
    refine ⟨qd.trans qc.symm,?_,fun _ _ => ec.trans ed.symm⟩
    rw [← RangesAdd.active_length,← RangesAdd.active_length]
    exact congrArg List.length (ec.trans ed.symm)
  next no => rw [if_neg no] at y;exact x.trans y.symm

variable {m : Model p}

theorem Total.every (h : Total m) : Every m := by
  intro c t ht
  obtain ⟨u,es,w⟩ := h c
  exact ⟨es,First.unique w.first ht ▸ w⟩

theorem Total.observe (h : Total m)
    (child : Quic.Baseline.Equal (RangesAdd.Registered.requirements m.child))
    {α : Type} (f : List m.Event → α) : Observation m f := by
  intro c d eq t u ht hu
  obtain ⟨es,a⟩ := h.every c t ht
  obtain ⟨fs,b⟩ := h.every d u hu
  refine ⟨es,fs,a,b,?_⟩
  obtain ⟨xs,x,rfl⟩ := a.trace
  obtain ⟨ys,y,rfl⟩ := b.trace
  rw [eq] at x ⊢
  rw [Nested.unique child x y]

theorem Total.equal (h : Total m)
    (child : Quic.Baseline.Equal (RangesAdd.Registered.requirements m.child)) :
    Quic.Baseline.Equal (requirements m) := by
  have every := h.every
  have gives : ∀ c t, Returned m c t → Gives m c t := fun c t r => (every c t r).choose_spec.result
  have results : Results m := by
    intro c t r
    have g := gives c t r
    refine ⟨g,g.status,?_⟩
    simp only [StreamLost.reference,(m.data c).state,(m.data c).params]
    exact g.bytes
  have rollback : Rollback m := fun c t r ne => False.elim (ne (gives c t r).status)
  have independent : Independent m := by
    intro c d eq t u ht hu
    have a := gives c t ht
    have b := gives d u hu
    refine ⟨a.status.trans b.status.symm,?_⟩
    rw [((m.data c).realizes a.bytes).2.2,((m.data d).realizes b.bytes).2.2,eq]
  have observe := h.observe child (α := List m.Event) id
  have cost : ∀ f : m.Event → Nat, Observation m (fun es => (es.map f).sum) :=
    fun _ => h.observe child _
  exact ⟨results,results,results,independent,rollback,⟨results,every⟩,
    every,⟨results,every⟩,every,every,every,⟨results,every⟩,⟨results,every⟩,
    ⟨registered p,child,every⟩,every,every,every,⟨h,every⟩,h,
    observe,observe,observe,cost,⟨results,observe⟩,cost,every,every,every,every⟩

end Quic.StreamLoss.Registered
