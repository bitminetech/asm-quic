import Proofs.QuicStreamAdvanceQueue

namespace Quic.StreamAdvance
open Quic.HeapAlloc Quic.HeapFree Quic.RangesAdd
open Quic.StreamDropRx (heapAfterRelease released_allocation readLE_agree)

variable {n s : Nat} {m u : Bytes} {h : Heap m n} {q : List Nat}

/-- A typed certificate tracks the allocator through every retiring step. -/
inductive Path (n s : Nat) :
    {m : Bytes} → Heap m n → List Nat → List Nat → {u : Bytes} → Heap u n → Prop where
  | stop {m : Bytes} {h : Heap m n} {q} (a : Queue h s q)
      (blocked : ∀ p rest, q = p::rest → (frontier s m).toNat < boundary s m p) :
      Path n s h q [] h
  | step {m u : Bytes} {h : Heap m n} {p rest released} {b : Block} {k : Heap u n}
      (a : Queue h s (p::rest)) (done : boundary s m p ≤ (frontier s m).toNat)
      (pick : allocatedBlock ((unlink_edit s p m rest).heap h a.slot) p = some b)
      (tail : Path n s (heapAfterRelease _ pick) rest released k) :
      Path n s h (p::rest) (p::released) k

theorem path_total (a : Queue h s q) :
    ∃ released u, ∃ k : Heap u n, Path n s h q released k := by
  induction q generalizing m with
  | nil => exact ⟨[],_,h,.stop a (by simp)⟩
  | cons p rest ih =>
    by_cases done : boundary s m p ≤ (frontier s m).toNat
    · obtain ⟨b,pick⟩ := a.block
      obtain ⟨released,u,k,tail⟩ := ih (a.step pick)
      exact ⟨_,u,k,.step a done pick tail⟩
    · refine ⟨[],_,h,.stop a ?_⟩
      rintro off tail eq
      cases eq
      omega

theorem Path.result {k : Heap u n} {released : List Nat} (a : Path n s h q released k) :
    Retire n s m q released u ∧ StreamSlot k s ∧ released <+: q ∧
      k.start = h.start ∧ k.top = h.top ∧
      ∀ p, (∃ b, allocatedBlock k p = some b) ↔ p ∉ released ∧ ∃ b, allocatedBlock h p = some b := by
  induction a with
  | @stop m h q a blocked =>
    refine ⟨?_, a.slot, by simp, rfl, rfl, fun p => by simp⟩
    cases q with
    | nil => exact .empty _
    | cons p rest => exact .partialChunk (blocked p rest rfl)
  | @step m u h p rest released b k a done pick tail ih =>
    obtain ⟨ref,slot,pr,st,top,ownership⟩ := ih
    refine ⟨.release done _ ⟨b,pick⟩ ref,slot,?_,st,top,?_⟩
    · obtain ⟨l,eq⟩ := pr
      exact ⟨l,congrArg (p :: ·) eq⟩
    · intro off
      rw [ownership, released_allocation _ pick]
      change (off ∉ released ∧ off ≠ p ∧ ∃ b, allocatedBlock h off = some b) ↔ _
      simp only [List.mem_cons, not_or, and_assoc, and_left_comm]

theorem finish_edit (s : Nat) (m : Bytes) : Edit s m (finish s m) := by
  intro i hi
  unfold streamBytes at hi
  unfold finish
  split
  · simp only [markFin, flagsField, Write.apply]
    rw [if_neg (by omega)]
  · rfl

theorem drain_queue (rs : List Interval) (a : Queue h s q)
    (entries : pending s m = rs) (hi : rs.length ≤ 6) :
    ∃ k : Heap (consume s m (frontier s m) rs) n, Queue k s q ∧
      k.start = h.start ∧ k.top = h.top ∧ k.blocks = h.blocks ∧ k.freeList = h.freeList := by
  induction rs generalizing m with
  | nil => exact ⟨h,a,rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    by_cases touch : r.start ≤ frontier s m
    · rw [consume, if_pos touch]
      let v := if frontier s m ≤ r.stop then r.stop else frontier s m
      have lim : RangesRemove.count m (ranges s) ≤ 6 := by rw [← size_pending, entries]; exact hi
      have step := ih (a.pop v lim) (pop_pending v entries lim) (by simp at hi; omega)
      rw [pop_frontier] at step
      exact step
    · rw [consume, if_neg touch]
      exact ⟨h,a,rfl,rfl,rfl,rfl⟩

end Quic.StreamAdvance
