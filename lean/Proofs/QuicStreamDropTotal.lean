import Proofs.QuicStreamDropReceiver

namespace Quic.StreamDrop
open Quic.HeapAlloc Quic.HeapFree

/-- The allocator after the send loop also witnesses that it is safe to
    perform the optional receive-side call. -/
theorem send_all {m : Bytes} {n stream : Nat} {h : Heap m n}
    {tx rx : List Nat} {done : Bool} (r : Receiver h stream rx done)
    (q : Chain h stream tx) (apart : (tx ++ rx).Nodup) :
    ∃ ws mid, Releases n stream m tx ws mid ∧ (∀ w ∈ ws, w.offset + w.width ≤ n) ∧
      ∃ k : Heap mid n, Receiver k stream rx done ∧ k.start = h.start ∧ k.top = h.top ∧
        ∀ p, (∃ b, allocatedBlock k p = some b) ↔ p ∉ tx ∧ ∃ b, allocatedBlock h p = some b := by
  induction tx generalizing m with
  | nil =>
    exact ⟨[], m, .empty m, by simp, h, r, rfl, rfl, fun p => by simp⟩
  | cons off rest ih =>
    let d := heapAfterDetach h r.slot rest
    obtain ⟨b, found⟩ := q.allocated off List.mem_cons_self
    have pick : allocatedBlock d off = some b := found
    obtain ⟨fresh, sep⟩ := List.nodup_cons.mp apart
    have next := r.step (rest := rest) pick (fun hit => fresh (List.mem_append_right _ hit))
    obtain ⟨ws, mid, cert, fit, k, remaining, start, top, transfer⟩ :=
      ih next (releasedTail h r.slot q pick) sep
    refine ⟨detach stream rest :: (writes d off ++ ws), mid, .cons d ⟨b, pick⟩ cert,
      ?_, k, remaining, start, top, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | heapWrite | tail
      · have lower := (head_bounds r.slot).2.1
        have high := h.containsHeap.2
        change StreamDrop.headField stream + 8 ≤ n
        omega
      · exact writes_fit d w heapWrite
      · exact fit w tail
    · intro p
      rw [transfer, released_allocation d pick]
      change (p ∉ rest ∧ p ≠ off ∧ ∃ b, allocatedBlock h p = some b) ↔ _
      simp only [List.mem_cons, not_or, and_assoc, and_left_comm]

def Ownership {m : Bytes} {n : Nat} (h : Heap m n) (out : Bytes) (released : List Nat) : Prop :=
  ∃ k : Heap out n, k.start = h.start ∧ k.top = h.top ∧
    ∀ p, (∃ b, allocatedBlock k p = some b) ↔
      p ∉ released ∧ ∃ b, allocatedBlock h p = some b

theorem total {m : Bytes} {n stream : Nat} {h : Heap m n}
    {tx rx : List Nat} (slot : StreamSlot h stream) (q : Chain h stream tx)
    (incoming : StreamDropRx.Chain h stream rx) (distinct : (tx ++ rx).Nodup) :
    ∃ out, Result n stream m tx rx out ∧ Ownership h out (retired m stream tx rx) := by
  have r : Receiver h stream rx (receiveDone m stream) := ⟨slot, incoming, rfl⟩
  obtain ⟨ws, mid, cert, fit, k, remaining, start, top, transfer⟩ := send_all r q distinct
  by_cases done : receiveDone m stream = true
  · obtain ⟨rs, out, result⟩ := StreamDropRx.release_all _ remaining.clear.slot remaining.clear.chain
    refine ⟨out, ⟨ws, mid, cert, fit, ?_⟩, ?_⟩
    · rw [if_pos done]
      exact ⟨rs, result.contents, result.capacity⟩
    · obtain ⟨last, hs, ht, allocation⟩ := result.allocator
      refine ⟨last, hs.trans start, ht.trans top, ?_⟩
      intro p
      rw [allocation]
      change (p ∉ rx ∧ ∃ b, allocatedBlock k p = some b) ↔ _
      rw [transfer]
      simp only [retired, if_pos done, List.mem_append, not_or, and_assoc, and_left_comm]
  · refine ⟨clear stream mid, ⟨ws, mid, cert, fit, ?_⟩,
      heapAfterClear k remaining.slot, start, top, ?_⟩
    · rw [if_neg done]
    · simp only [retired, if_neg done, List.append_nil]
      exact transfer

end Quic.StreamDrop
