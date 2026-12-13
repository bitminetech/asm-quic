import Proofs.QuicStreamDropRxRebuild

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

/-- Re-establish the full encoded allocator invariant after the checked
    heap-free byte effect. Every field is derived from the initial partition,
    ordered list edits and independently calculated released block. -/
def heapAfterRelease {m : Bytes} {n off : Nat} (h : Heap m n) {a : Block}
    (pick : allocatedBlock h off = some a) : Heap (after h off) n := by
  let r := coalesce h (h.top - a.order) a.offset a.order
  have am : a ∈ h.blocks := (allocatedBlock_spec pick).1
  have live : a.free = false := (allocatedBlock_spec pick).2.1
  have part : Partition h.top (released r a h.blocks) := released_partition h am
  refine {
    start := h.start
    top := h.top
    blocks := released r a h.blocks
    freeList := releasedList r h.freeList
    sizeWord := (release_fixed_below h (by decide)).trans h.sizeWord
    startWord := (release_fixed_below h (by decide)).trans h.startWord
    size := (release_fixed_below h (by decide)).trans h.size
    minimum := h.minimum
    maximum := h.maximum
    startAligned := h.startAligned
    containsHeap := h.containsHeap
    uniqueBlock := part.nodup
    complete := part.complete
    headers := ?_
    used := ?_
    listed := ?_
    heads := ?_
    links := ?_
  }
  · intro b m
    obtain ⟨lo, geom⟩ := part.aligned b m
    obtain ⟨ord, free⟩ := released_headers h pick b m
    exact ⟨lo, geom.orderBound, Nat.mod_eq_zero_of_dvd geom.aligned, geom.fits, ord, free⟩
  · exact (released_used h pick).trans (allocatedBytes_released h am live r).symm
  · intro k
    refine ⟨releasedList_nodup h live am k, ?_, ?_⟩
    · intro b hm free order
      cases b with
      | mk offset oldOrder flag =>
        dsimp at free order
        subst flag oldOrder
        exact (lists_refine_partition h live k offset).mpr hm
    · intro p mem
      exact (lists_refine_partition h live k p).mp mem
  · exact fun k valid => (release_list_encoding h pick k valid).head
  · intro order i q present
    have qMem := List.mem_of_getElem? present
    have block := (lists_refine_partition h live order q).mp qMem
    have valid : order < 64 :=
      Nat.lt_of_le_of_lt (part.aligned _ block).2.orderBound h.maximum
    exact (release_list_encoding h pick order valid).links i q present

theorem allocations {m : Bytes} {n off : Nat} (h : Heap m n) :
    (∃ b, allocatedBlock h off = some b) ↔
      ∃ b ∈ h.blocks, b.free = false ∧ off = payloadOffset h.start b.offset := by
  constructor
  · rintro ⟨b, found⟩
    exact ⟨b, allocatedBlock_spec found⟩
  · rintro ⟨b, member, free, address⟩
    by_cases hit : allocatedBlock h off = none
    · unfold allocatedBlock at hit
      have rejected := List.find?_eq_none.mp hit b member
      simp [free, address] at rejected
    · cases h : allocatedBlock h off with
      | none => exact False.elim (hit h)
      | some b => exact ⟨b, rfl⟩

theorem released_allocation {m : Bytes} {n off other : Nat} (h : Heap m n) {a : Block}
    (pick : allocatedBlock h off = some a) :
    (∃ b, allocatedBlock (heapAfterRelease h pick) other = some b) ↔
      other ≠ off ∧ (∃ b, allocatedBlock h other = some b) := by
  obtain ⟨old, live, address⟩ := allocatedBlock_spec pick
  let r := coalesce h (h.top - a.order) a.offset a.order
  rw [allocations, allocations]
  change (∃ b ∈ released r a h.blocks, b.free = false ∧
    other = payloadOffset h.start b.offset) ↔ _
  constructor
  · rintro ⟨b, now, allocated, same⟩
    obtain ⟨member, different⟩ := (released_allocated h.uniqueBlock r a b allocated).mp now
    refine ⟨?_, ⟨b, member, allocated, same⟩⟩
    intro eq
    have addr : b.offset = a.offset := by unfold payloadOffset at *; omega
    have separated := blocks_apart h member old different
    have s₁ := blockBytes_pos b.order
    have s₂ := blockBytes_pos a.order
    omega
  · rintro ⟨different, b, member, allocated, same⟩
    refine ⟨b, (released_allocated h.uniqueBlock r a b allocated).mpr ⟨member, ?_⟩, allocated, same⟩
    intro eq
    subst b
    exact different (same.trans address.symm)

theorem detachedSlot {m : Bytes} {n stream : Nat} (h : Heap m n)
    (slot : StreamSlot h stream) (rest : List Nat) : StreamSlot (heapAfterDetach h slot rest) stream := by
  refine ⟨?_, slot.outsideFixed, slot.beforeHeap, slot.aligned, ?_⟩
  · rw [detach_read slot rest streamTableField 8 (Or.inl (by decide)),
      detach_read slot rest streamCountField 8 (Or.inl (by decide))]
    exact slot.index
  · have same : readLE ((detach stream rest).apply m) (stream + 4) 4 = readLE m (stream + 4) 4 :=
      write_other m (detach stream rest) _ _ (Or.inr (by unfold detach StreamDropRx.headField; dsimp; omega))
    exact same.trans slot.live

theorem releasedSlot {m : Bytes} {n stream off : Nat} (h : Heap m n)
    (slot : StreamSlot h stream) {a : Block} (pick : allocatedBlock h off = some a) :
    StreamSlot (heapAfterRelease h pick) stream := by
  refine ⟨?_, slot.outsideFixed, slot.beforeHeap, slot.aligned, ?_⟩
  · rw [release_fixed_below h (off := off) (pos := streamTableField) (width := 8) (by decide),
      release_fixed_below h (off := off) (pos := streamCountField) (width := 8) (by decide)]
    exact slot.index
  · exact (release_preserves_stream h slot pick (pos := stream + 4) (width := 4)
      (by unfold streamBytes; omega)).trans slot.live

end Quic.StreamDropRx
