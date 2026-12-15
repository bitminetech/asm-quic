import Proofs.QuicStreamDropLoop

namespace Quic.StreamDrop
open Quic.HeapAlloc Quic.HeapFree

/-- Resources that survive every send-side iteration, including a buddy
    coalescence adjacent to an allocation owned by the receive queue. -/
structure Receiver {m : Bytes} {n : Nat} (h : Heap m n) (stream : Nat)
    (rx : List Nat) (done : Bool) : Prop where
  slot : StreamSlot h stream
  chain : StreamDropRx.Chain h stream rx
  flag : receiveDone m stream = done

theorem field_slot {m : Bytes} {n stream : Nat} {h : Heap m n}
    (slot : StreamSlot h stream) {w : Write} (ok : Field stream w) :
    StreamSlot (heapAfterField h slot ok) stream := by
  refine ⟨?_, slot.outsideFixed, slot.beforeHeap, slot.aligned, ?_⟩
  · rw [field_read slot ok streamTableField 8 (Or.inl (by decide)),
      field_read slot ok streamCountField 8 (Or.inl (by decide))]
    exact slot.index
  · exact (write_other m w _ _ (Or.inr (by unfold Field at ok; omega))).trans slot.live

theorem Receiver.update {m : Bytes} {n stream : Nat} {h : Heap m n}
    {rx : List Nat} {done : Bool} (r : Receiver h stream rx done)
    {w : Write} (ok : Field stream w)
    (apart : WriteApart w (StreamDropRx.headField stream) 8)
    (flags : WriteApart w (flagsField stream) 8) :
    Receiver (heapAfterField h r.slot ok) stream rx done := by
  refine ⟨field_slot r.slot ok, ⟨r.chain.distinct, ?_, ?_, r.chain.allocated⟩, ?_⟩
  · exact (write_other m w _ _ apart).trans r.chain.head
  · intro i off hit
    obtain ⟨b, found⟩ := r.chain.allocated off (List.mem_of_getElem? hit)
    have pos := (allocatedBlock_spec found).2.2
    unfold payloadOffset at pos
    rw [field_read r.slot ok (off + nextOffset) 8 (Or.inr (by omega))]
    exact r.chain.links i off hit
  · unfold receiveDone
    rw [write_other m w _ _ flags]
    exact r.flag

theorem Receiver.release {m : Bytes} {n stream off : Nat} {h : Heap m n}
    {rx : List Nat} {done : Bool} (r : Receiver h stream rx done) {a : Block}
    (pick : allocatedBlock h off = some a) (outside : off ∉ rx) :
    Receiver (heapAfterRelease h pick) stream rx done := by
  refine ⟨releasedSlot h r.slot pick, ⟨r.chain.distinct, ?_, ?_, ?_⟩, ?_⟩
  · exact (release_preserves_stream h r.slot pick (pos := StreamDropRx.headField stream)
      (width := 8) (by unfold StreamDropRx.headField streamBytes; omega)).trans r.chain.head
  · intro i p hit
    have member : p ∈ rx := List.mem_of_getElem? hit
    obtain ⟨b, found⟩ := r.chain.allocated p member
    obtain ⟨bMem, bLive, pEq⟩ := allocatedBlock_spec found
    have notFirst : b ≠ a := by
      intro eq
      subst b
      exact outside ((pEq.trans (allocatedBlock_spec pick).2.2.symm) ▸ member)
    have bSize := block_min (h.headers _ bMem).1
    have within : h.start + b.offset ≤ p + nextOffset ∧
        p + nextOffset + 8 ≤ h.start + b.offset + blockBytes b.order := by
      unfold payloadOffset headerBytes at pEq
      unfold nextOffset
      omega
    exact (release_preserves_other_block h pick bMem bLive notFirst _ 8 within).trans
      (r.chain.links i p hit)
  · intro p mem
    exact (released_allocation h pick).mpr
      ⟨fun same => outside (same ▸ mem), r.chain.allocated p mem⟩
  · unfold receiveDone
    rw [release_preserves_stream h r.slot pick (pos := flagsField stream)
      (width := 8) (by unfold flagsField streamBytes; omega)]
    exact r.flag

theorem Receiver.step {m : Bytes} {n stream off : Nat} {h : Heap m n}
    {rx rest : List Nat} {done : Bool} (r : Receiver h stream rx done) {a : Block}
    (pick : allocatedBlock (heapAfterDetach h r.slot rest) off = some a) (outside : off ∉ rx) :
    Receiver (heapAfterRelease (heapAfterDetach h r.slot rest) pick) stream rx done := by
  have next := r.update (detach_field stream rest)
    (Or.inl (by simp [detach, headField, StreamDropRx.headField]))
    (Or.inr (by simp [detach, headField, flagsField]))
  exact next.release pick outside

theorem tail_field (stream : Nat) : Field stream (clearTail stream) := by
  simp [Field, clearTail, tailField, streamBytes]

theorem lost_field (stream : Nat) : Field stream (clearLost stream) := by
  simp [Field, clearLost, lostField, streamBytes]

def heapAfterClear {m : Bytes} {n stream : Nat} (h : Heap m n) (slot : StreamSlot h stream) :
    Heap (clear stream m) n :=
  heapAfterField _ (field_slot slot (tail_field stream)) (lost_field stream)

theorem Receiver.clear {m : Bytes} {n stream : Nat} {h : Heap m n}
    {rx : List Nat} {done : Bool} (r : Receiver h stream rx done) :
    Receiver (heapAfterClear h r.slot) stream rx done := by
  have tail := r.update (tail_field stream)
    (Or.inl (by simp [clearTail, tailField, StreamDropRx.headField]))
    (Or.inr (by simp [clearTail, tailField, flagsField]))
  exact tail.update (lost_field stream)
    (Or.inl (by simp [clearLost, lostField, StreamDropRx.headField]))
    (Or.inr (by simp [clearLost, lostField, flagsField]))

end Quic.StreamDrop
