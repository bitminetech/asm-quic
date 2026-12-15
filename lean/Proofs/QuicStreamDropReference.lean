import Reference.QuicStreamDrop
import Proofs.QuicStreamDropRxView

namespace Quic.StreamDrop

export Quic.StreamDropRx (heapAfterRelease released_allocation releasedSlot
  release_preserves_stream release_preserves_other_block read_write_eq
  readLE_bound write_other view_read viewHeap viewSlot view_allocated apply_view fold_view viewAfter viewWrites)

open Quic.HeapAlloc
open Quic.HeapFree (WriteApart read_unchanged allocatedBlock allocatedBlock_pos allocatedBlock_spec)

theorem head_bounds {m : Bytes} {n stream : Nat} {h : Heap m n} (p : StreamSlot h stream) :
    fixedBytes ≤ headField stream ∧ headField stream + 8 ≤ h.start ∧
      headField stream % 8 = 0 := by
  have below := p.beforeHeap
  have above := p.outsideFixed
  have aligned := p.aligned
  unfold headField streamBytes at *
  omega

theorem first_cons (off : Nat) (rest : List Nat) :
    first (off :: rest) = off := rfl

theorem chain_cons_head {m : Bytes} {n stream off : Nat} {h : Heap m n} {rest : List Nat}
    (chain : Chain h stream (off :: rest)) :
    readLE m (headField stream) 8 = off ∧
      readLE m (off + nextOffset) 8 = first rest := by
  refine ⟨chain.head, ?_⟩
  have next := chain.links 0 off rfl
  cases rest <;> exact next

theorem chain_payload_bounds {m : Bytes} {n stream off : Nat} {h : Heap m n} {offsets : List Nat}
    (chain : Chain h stream offsets) (mem : off ∈ offsets) :
    0 < off ∧ off + 8 ≤ n ∧ off % 8 = 0 := by
  obtain ⟨b, found⟩ := chain.allocated off mem
  obtain ⟨member, _, eq⟩ := allocatedBlock_spec found
  obtain ⟨positive, inside⟩ := allocatedBlock_pos found
  have aligned := (Quic.HeapFree.block_bounds h member).1
  have base := h.startAligned
  unfold Quic.HeapFree.payloadOffset headerBytes at eq
  exact ⟨positive, inside, by omega⟩

def Field (stream : Nat) (w : Write) : Prop :=
  stream + 8 ≤ w.offset ∧ w.offset + w.width ≤ stream + streamBytes

theorem field_apart {m : Bytes} {n stream : Nat} {h : Heap m n}
    (p : StreamSlot h stream) {wrt : Write} (ok : Field stream wrt) (a w : Nat)
    (separated : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    WriteApart (wrt) a w := by
  have lower := p.outsideFixed
  have upper := p.beforeHeap
  have bounds := ok
  rcases separated with lo | hi
  · exact Or.inr (by unfold Field at bounds; omega)
  · exact Or.inl (by unfold Field at bounds; omega)

theorem field_read {m : Bytes} {n stream : Nat} {h : Heap m n}
    (p : StreamSlot h stream) {wrt : Write} (ok : Field stream wrt) (a w : Nat)
    (separated : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    readLE ((wrt).apply m) a w = readLE m a w := by
  apply read_unchanged [wrt] m a w
  intro write hw
  simp only [List.mem_singleton] at hw
  subst write
  exact field_apart p ok a w separated

/-- Updates within the live slot leave every encoded allocator field intact. -/
def heapAfterField {m : Bytes} {n stream : Nat} (h : Heap m n)
    (p : StreamSlot h stream) {wrt : Write} (ok : Field stream wrt) :
    Heap ((wrt).apply m) n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (field_read p ok 0 8 (Or.inl (by decide))).trans h.sizeWord
  startWord := (field_read p ok heapOffsetField 8 (Or.inl (by decide))).trans h.startWord
  size := (field_read p ok heapSizeField 8 (Or.inl (by decide))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b member := by
    obtain ⟨minOrder, maxOrder, align, within, order, free⟩ := h.headers b member
    rw [field_read p ok (h.start + b.offset) 4 (Or.inr (by omega)),
      field_read p ok (h.start + b.offset + 4) 4 (Or.inr (by omega))]
    exact ⟨minOrder, maxOrder, align, within, order, free⟩
  used := (field_read p ok heapUsedField 8 (Or.inl (by decide))).trans h.used
  listed := h.listed
  heads order bound :=
    (field_read p ok (Quic.HeapAlloc.headField order) 8
      (Or.inl (Quic.HeapAlloc.head_fits bound))).trans (h.heads order bound)
  links order index off found := by
    rw [field_read p ok (h.start + off + 8) 8 (Or.inr (by omega)),
      field_read p ok (h.start + off + 16) 8 (Or.inr (by omega))]
    exact h.links order index off found

theorem detach_field (stream : Nat) (rest : List Nat) : Field stream (detach stream rest) := by
  simp [Field, detach, headField, streamBytes]

def heapAfterDetach {m : Bytes} {n stream : Nat} (h : Heap m n)
    (p : StreamSlot h stream) (rest : List Nat) :=
  heapAfterField h p (detach_field stream rest)

theorem detach_read {m : Bytes} {n stream : Nat} {h : Heap m n}
    (p : StreamSlot h stream) (rest : List Nat) (a w : Nat)
    (separated : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    readLE ((detach stream rest).apply m) a w = readLE m a w :=
  field_read p (detach_field stream rest) a w separated

theorem detach_allocated {m : Bytes} {n stream off : Nat} (h : Heap m n)
    (p : StreamSlot h stream) (rest : List Nat) :
    allocatedBlock (heapAfterDetach h p rest) off = allocatedBlock h off := rfl

theorem detachedSlot {m : Bytes} {n stream : Nat} (h : Heap m n)
    (slot : StreamSlot h stream) (rest : List Nat) : StreamSlot (heapAfterDetach h slot rest) stream := by
  refine ⟨?_, slot.outsideFixed, slot.beforeHeap, slot.aligned, ?_⟩
  · rw [detach_read slot rest streamTableField 8 (Or.inl (by decide)),
      detach_read slot rest streamCountField 8 (Or.inl (by decide))]
    exact slot.index
  · have same : readLE ((detach stream rest).apply m) (stream + 4) 4 = readLE m (stream + 4) 4 :=
      write_other m (detach stream rest) _ _ (Or.inr (by unfold detach StreamDrop.headField; dsimp; omega))
    exact same.trans slot.live

theorem viewChain {original actual : Bytes} {extent stream : Nat} {h : Heap original extent}
    (view : ∀ i < extent, actual i = original i) (slot : StreamSlot h stream) {offsets : List Nat}
    (chain : Chain h stream offsets) : Chain (viewHeap h view) stream offsets := by
  refine ⟨chain.distinct, ?_, ?_, chain.allocated⟩
  · have fixed := h.containsHeap
    have within := (head_bounds slot).2.1
    rw [view_read view (by omega)]
    exact chain.head
  · intro index off hit
    have within := (chain_payload_bounds chain (List.mem_of_getElem? hit)).2.1
    rw [view_read view (by simpa [nextOffset] using within)]
    exact chain.links index off hit

end Quic.StreamDrop
