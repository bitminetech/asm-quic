import Proofs.QuicStreamAdvanceEdit

namespace Quic.StreamAdvance

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (readLE_agree heapAfterRelease releasedSlot released_allocation
  release_preserves_stream release_preserves_other_block read_write_eq)
open Quic.StreamDrop (chain_cons_head)

variable {m u : Bytes} {n s p : Nat} {h : Heap m n} {q : List Nat}

theorem Queue.pop (a : Queue h s q) (v : BitVec 64)
    (hi : RangesRemove.count m (ranges s) ≤ 6) :
    Queue ((pop_edit v hi).heap h a.slot) s q := by
  have preserve (i : Nat) (lo : i + 8 ≤ s+112) :
      readLE (StreamAdvance.pop s m v) i 8 = readLE m i 8 :=
    readLE_agree fun j hj => pop_outside s m v _ (Or.inl (by omega)) hi
  have e := pop_edit v hi
  refine ⟨e.slot a.slot, e.chain a.slot a.chain ?_, ?_⟩
  · rw [preserve _ (by unfold StreamAdvance.headField; omega)]
    exact a.chain.head
  · have sizes : q.map (chunkSize (StreamAdvance.pop s m v)) = q.map (chunkSize m) :=
      List.map_congr_left fun off om => e.payload a.slot (a.chain.allocated off om) 8
    rw [sizes, preserve _ (by unfold baseField; omega)]
    exact a.bounded

theorem Queue.capacity (a : Queue h s (p::q)) :
    boundary s m p + (q.map (chunkSize m)).sum < 2^64 := by
  have bound := a.bounded
  simpa only [boundary, List.map_cons, List.sum_cons, Nat.add_assoc] using bound

theorem Queue.block (a : Queue h s (p::q)) :
    ∃ b, allocatedBlock ((unlink_edit s p m q).heap h a.slot) p = some b :=
  a.chain.allocated p (by simp)

theorem Queue.length_fits (a : Queue h s (p::q)) : p + 16 ≤ n := by
  obtain ⟨b,hb⟩ := a.chain.allocated p (by simp)
  obtain ⟨mem,_,eq⟩ := allocatedBlock_spec hb
  have := block_min (h.headers b mem).1
  have := (h.headers b mem).2.2.2.1
  have := h.containsHeap.2
  unfold payloadOffset headerBytes at eq
  omega

theorem unlink_base (a : Queue h s (p::q)) :
    readLE (unlink s m p q) (baseField s) 8 = boundary s m p := by
  have bound : boundary s m p < 256^8 := by have := a.capacity; omega
  let shifted := (advanceBase s (boundary s m p)).apply m
  have eq : readLE shifted (baseField s) 8 = boundary s m p :=
    (read_write_eq m (advanceBase s (boundary s m p))).trans (Nat.mod_eq_of_lt bound)
  unfold unlink
  split
  · rw [StreamDrop.write_other _ (clearTail s) _ _ (Or.inl (by simp [baseField,clearTail,tailField]))]
    rw [StreamDrop.write_other _ (detach s q) _ _ (Or.inl (by
      simp [detach,baseField,StreamAdvance.headField]))]
    exact eq
  · rw [StreamDrop.write_other _ (detach s q) _ _ (Or.inl (by
      simp [detach,baseField,StreamAdvance.headField]))]
    exact eq

theorem Queue.step (a : Queue h s (p::q)) {b : Block}
    (pick : allocatedBlock ((unlink_edit s p m q).heap h a.slot) p = some b) :
    Queue (heapAfterRelease _ pick) s q := by
  let e := unlink_edit s p m q
  let k := e.heap h a.slot
  have slot : StreamSlot k s := e.slot a.slot
  obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp a.chain.distinct
  have original (off : Nat) (om : off ∈ q) : ∃ other, allocatedBlock k off = some other :=
    a.chain.allocated off (List.mem_cons_of_mem _ om)
  have different (off : Nat) (om : off ∈ q) : off ≠ p := by
    intro eq
    exact fresh (eq ▸ om)
  have same (off : Nat) (om : off ∈ q) (i : Nat) (small : i ≤ 8) :
      readLE (after k p) (off+i) 8 = readLE m (off+i) 8 := by
    obtain ⟨other, hit⟩ := original off om
    obtain ⟨mem,live,addr⟩ := allocatedBlock_spec hit
    have ne : other ≠ b := by
      intro eq
      subst other
      exact different off om (addr.trans (allocatedBlock_spec pick).2.2.symm)
    have size := block_min (k.headers _ mem).1
    unfold payloadOffset headerBytes at addr
    rw [release_preserves_other_block k pick mem live ne _ _ (by omega)]
    exact e.payload a.slot (a.chain.allocated off (List.mem_cons_of_mem _ om)) i
  refine ⟨releasedSlot k slot pick, ⟨distinct, ?_, ?_, ?_⟩, ?_⟩
  · rw [release_preserves_stream k slot pick (by unfold StreamAdvance.headField streamBytes; omega)]
    exact unlink_head a.chain
  · intro i off hit
    rw [same off (List.mem_of_getElem? hit) nextOffset (by decide)]
    exact a.chain.links (i+1) off hit
  · intro off om
    exact (released_allocation k pick).mpr ⟨different off om, original off om⟩
  · have sizes : q.map (chunkSize (after k p)) = q.map (chunkSize m) :=
      List.map_congr_left fun off om => same off om 8 (by decide)
    change readLE (after k p) (baseField s) 8 + (q.map (chunkSize (after k p))).sum < _
    rw [sizes, release_preserves_stream k slot pick (by unfold baseField streamBytes; omega),
      unlink_base a]
    exact a.capacity

end Quic.StreamAdvance
