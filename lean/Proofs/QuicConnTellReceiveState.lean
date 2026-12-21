import Proofs.QuicConnTellFlowEdits

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.StreamTell (State Segment takeData retain)
open Quic.StreamTell.Registered (Matches put consume dropHead keepSuffix afterCredit
  willRelease beforeRelease finishArena ReceiveChanges NoticeChanges)
open Quic.StreamDropRx (heapAfterRelease viewHeap)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {m t u : Bytes} {n start : Nat} {l : StreamFree.Layout}
    {h : Heap m n} {k : Heap t n} {keep edit : Nat → Prop}
    {s out : State} {q : StreamTell.Request} {rs : List Nat} {more : Bool}
    {x : Segment} {xs : List Segment}

theorem releaseStep {mid after : Bytes} (w : Window l h.start) (s : State) (x : Segment)
    (xs : List Segment) (amount : Nat) (credit : CreditView l m s)
    (unlink : Matches n mid (dropHead l m s xs amount))
    (heap : Heap mid n) (live : ∃ a, allocatedBlock heap x.block = some a)
    (returned : Matches n after (HeapFree.after heap x.block)) :
    ∃ k : Heap after n, Transit h k (FlowEdit l) (fun i => i ≠ x.block) [x.block] ∧
      CreditView l after (takeData s x amount) := by
  have edits : Edits h (FlowEdit l) (fun i => i ≠ x.block) mid :=
    (flowStream (consumeEdits w s amount) w (d := 304) (by decide) (by decide)
      (BitVec.ofNat 64 (StreamDropRx.first (xs.map Segment.block)))).view unlink
  have one := edits.transit.thenStep (Transit.view _ heap (fun _ _ => rfl))
  have next : CreditView l mid (takeData s x amount) :=
    ((credit.consume w x amount).touchStream w 304
      (BitVec.ofNat 64 (StreamDropRx.first (xs.map Segment.block)))).view (w.bound (h := h)) unlink
  obtain ⟨a,pick⟩ := live
  have free := Transit.release (edit := SlotEdit l) (keep := fun i => i ≠ x.block) pick (by simp)
  let k := viewHeap (heapAfterRelease heap pick) returned
  have last := free.thenStep (Transit.view _ k returned)
  exact ⟨k,one.thenStep last.slot,next.slots (w.move one) last⟩

theorem receiveState (run : ReceiveChanges l n q m s t out more) (w : Window l h.start)
    (credit : CreditView l m s) (live : QueueLive h keep s.queue) :
    ∃ (k : Heap t n) (released : List Nat), out.released = s.released ++ released ∧
      Transit h k (FlowEdit l) keep released ∧ CreditView l t out ∧
      ∀ x ∈ out.queue, ¬ keep x.block := by
  induction run with
  | empty | gap | short => exact ⟨h,[],(List.append_nil _).symm,.refl _,credit,live.away⟩
  | @split m s x xs amount dst queue _ _ _ _ effect =>
    rw [queue] at live
    have first := consumeEdits (keep := fun _ => True) (h := h) w s amount
    have tail := (partialEdits live s amount w).view effect
    have one := first.transit.widen (more := FlowEdit l) (fewer := keep) (fun _ h => h) (fun _ _ => trivial)
    have last := tail.transit
    have view := (credit.consume w x amount).slots (w.move one) last
    refine ⟨tail.heap,[],(List.append_nil _).symm,one.thenStep last.slot,view.change rfl rfl rfl,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|hy
    · exact live.away x List.mem_cons_self
    · exact live.away y (.tail _ hy)
  | @release m s x xs amount mid after dst final more queue _ _ _ _ unlink heap owned returned _ ih =>
    rw [queue] at live
    obtain ⟨k,one,next⟩ := releaseStep (h := h) w s x xs amount credit unlink heap owned returned
    have first := one.widen (more := FlowEdit l) (fewer := keep) (fun _ h => h) (by
      intro i hit bad
      subst i
      exact live.away x List.mem_cons_self hit)
    obtain ⟨y,rs,seq,last,view,away⟩ := ih (h := k) (w.move first)
      (next.change rfl rfl rfl) (live.tail one)
    refine ⟨y,[x.block] ++ rs,?_,first.thenStep last,view,away⟩
    exact seq.trans (List.append_assoc _ _ _)

theorem noticeState {fs} (run : NoticeChanges l n q fs m s t out more)
    (w : Window l h.start) (credit : CreditView l m s) :
    ∃ k : Heap t n, Transit h k (SlotEdit l) keep [] ∧ CreditView l t out ∧
      out.released = s.released := by
  induction run with
  | done | short => exact ⟨h,.refl _,credit,rfl⟩
  | skip _ _ ih => exact ih w credit
  | @emit f fs m s mid dst out more _ _ effect _ ih =>
    have edits := ((Edits.refl h (SlotEdit l) keep).stream w (d := f.offset)
      (by cases f <;> decide) (by cases f <;> decide) (f.value q s)).view effect
    have one := edits.transit
    have view : CreditView l mid (f.result q s) := by
      cases f <;> exact (credit.slots w one).change rfl rfl rfl
    obtain ⟨k,next,v,eq⟩ := ih (h := edits.heap) (w.move one) view
    exact ⟨k,one.thenStep next,v,eq.trans (by cases f <;> rfl)⟩

end Quic.ConnTell.Registered
