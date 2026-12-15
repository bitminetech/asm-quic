import Proofs.QuicStreamDropTotal

namespace Quic.StreamDrop
open Quic.HeapAlloc Quic.HeapFree

/-- Track the actual post-loop allocator, including the order of free
    lists. This is the allocator from which the receive call will start. -/
inductive Traversal (n stream : Nat) :
    {m : Bytes} → Heap m n → List Nat → {out : Bytes} → Heap out n → Prop where
  | nil {m : Bytes} {h : Heap m n} : Traversal n stream h [] h
  | cons {m out : Bytes} {h : Heap m n} (slot : StreamSlot h stream)
      {off : Nat} {rest : List Nat} {b : Block} {k : Heap out n}
      (pick : allocatedBlock (heapAfterDetach h slot rest) off = some b)
      (tail : Traversal n stream (heapAfterRelease (heapAfterDetach h slot rest) pick) rest k) :
      Traversal n stream h (off :: rest) k

variable {m out : Bytes} {n stream : Nat} {h : Heap m n} {k : Heap out n}
  {tx rx : List Nat} {done : Bool}

theorem Traversal.ownership (path : Traversal n stream h tx k) :
    k.start = h.start ∧ k.top = h.top ∧
      ∀ p, (∃ b, allocatedBlock k p = some b) ↔ p ∉ tx ∧ ∃ b, allocatedBlock h p = some b := by
  induction path with
  | nil => exact ⟨rfl, rfl, fun _ => by simp⟩
  | @cons _ _ h slot off rest _ _ pick _ ih =>
    refine ⟨ih.1, ih.2.1, ?_⟩
    intro p
    rw [ih.2.2, released_allocation _ pick]
    change (p ∉ rest ∧ p ≠ off ∧ ∃ b, allocatedBlock h p = some b) ↔ _
    simp only [List.mem_cons, not_or, and_assoc, and_left_comm]

theorem Traversal.receiver (path : Traversal n stream h tx k)
    (r : Receiver h stream rx done) (sep : (tx ++ rx).Nodup) : Receiver k stream rx done := by
  induction path with
  | nil => exact r
  | @cons _ _ h slot off rest _ _ pick _ ih =>
    obtain ⟨fresh, apart⟩ := List.nodup_cons.mp sep
    exact ih (r.step (rest := rest) pick (fun hit => fresh (List.mem_append_right _ hit))) apart

end Quic.StreamDrop
