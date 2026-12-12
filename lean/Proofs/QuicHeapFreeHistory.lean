import Proofs.QuicHeapFreeReadFrame

namespace Quic.HeapFree

open Quic.HeapAlloc

def usedWrite (mem : Bytes) (anchor : Block) : Write :=
  ⟨heapUsedField, 8, readLE mem heapUsedField 8 - blockBytes anchor.order⟩

def mergedWrites {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (history : List Merge) : List Write :=
  history.flatMap fun m => unlink heap.start m.order (heap.freeList m.order) m.removed

def prefixWrites {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (anchor : Block) (history : List Merge) : List Write :=
  usedWrite mem anchor :: mergedWrites heap history

structure History {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (anchor : Block) (offset order : Nat) (history : List Merge) : Prop where
  anchorMember : anchor ∈ heap.blocks
  anchorAllocated : anchor.free = false
  aligned : AlignedBlock offset order heap.top
  coversAnchor : offset ≤ anchor.offset ∧ anchor.offset < offset + blockBytes order
  orderLower : anchor.order ≤ order
  removed : ∀ merge ∈ history, ⟨merge.removed, merge.order, true⟩ ∈ heap.blocks ∧
    merge.order < order ∧ offset ≤ merge.removed ∧ merge.removed < offset + blockBytes order

theorem history_start {mem : Bytes} {extent : Nat} {heap : Heap mem extent}
    {anchor : Block} (member : anchor ∈ heap.blocks) (allocated : anchor.free = false) :
    History heap anchor anchor.offset anchor.order [] :=
  ⟨member, allocated, originalAligned heap member, ⟨Nat.le_refl _,
    Nat.lt_add_of_pos_right (blockBytes_pos _)⟩, Nat.le_refl _, by simp⟩

theorem history_merge {mem : Bytes} {extent : Nat} {heap : Heap mem extent}
    {anchor : Block} {offset order : Nat} {history : List Merge}
    (h : History heap anchor offset order history) (below : order < heap.top)
    (merged : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks) :
    History heap anchor (min offset (buddyOffset offset order)) (order + 1)
      (history ++ [⟨order, buddyOffset offset order⟩]) := by
  refine ⟨h.anchorMember, h.anchorAllocated, (buddy_aligned h.aligned below).1,
    covers_survives_merge h.aligned.aligned h.coversAnchor, Nat.le_trans h.orderLower (Nat.le_succ _), ?_⟩
  intro merge belongs
  rw [List.mem_append, List.mem_singleton] at belongs
  rcases belongs with earlier | rfl
  · obtain ⟨member, small, lo, hi⟩ := h.removed merge earlier
    exact ⟨member, Nat.lt_succ_of_lt small, covers_survives_merge h.aligned.aligned ⟨lo, hi⟩⟩
  · obtain ⟨_, positions⟩ := buddy_pair h.aligned.aligned
    refine ⟨merged, Nat.lt_succ_self _, Nat.min_le_right _ _, ?_⟩
    change buddyOffset offset order < _
    have positive := blockBytes_pos order
    rw [block_double, Nat.mul_two]
    rcases positions with ⟨_, atLeft⟩ | ⟨_, atRight⟩
    · omega
    · omega

private theorem heap_after_used {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (anchor : Block) (base width : Nat) (lo : heap.start ≤ base) :
    WriteApart (usedWrite mem anchor) base width := by
  have fixed := heap.containsHeap.1
  unfold WriteApart usedWrite heapUsedField fixedBytes at *
  exact Or.inl (by dsimp; omega)

private theorem head_after_used (mem : Bytes) (anchor : Block) (k : Nat) :
    WriteApart (usedWrite mem anchor) (headField k) 8 := by
  unfold WriteApart usedWrite heapUsedField headField
  exact Or.inl (by dsimp; omega)

theorem history_head {mem : Bytes} {extent : Nat} {heap : Heap mem extent}
    {anchor : Block} {offset order : Nat} {history : List Merge}
    (h : History heap anchor offset order history) :
    readLE (applyWrites (prefixWrites heap anchor history) mem) (headField order) 8 =
      link (heap.freeList order).head? := by
  have bound := Nat.lt_of_le_of_lt h.aligned.orderBound heap.maximum
  rw [← heap.heads order bound]
  apply read_unchanged
  intro w written
  simp only [prefixWrites, List.mem_cons, mergedWrites, List.mem_flatMap] at written
  rcases written with rfl | ⟨m, mh, written⟩
  · exact head_after_used mem anchor order
  · have old := (h.removed m mh).2.1
    exact unlink_head_apart heap bound (by omega) written

theorem history_links {mem : Bytes} {extent : Nat} {heap : Heap mem extent}
    {anchor : Block} {offset order : Nat} {history : List Merge}
    (h : History heap anchor offset order history) {b : Block} (member : b ∈ heap.blocks)
    (same : b.order = order) (field : Nat) (lo : 8 ≤ field) (hi : field + 8 ≤ 24) :
    readLE (applyWrites (prefixWrites heap anchor history) mem) (heap.start + b.offset + field) 8 =
      readLE mem (heap.start + b.offset + field) 8 := by
  apply read_unchanged
  intro w written
  simp only [prefixWrites, List.mem_cons, mergedWrites, List.mem_flatMap] at written
  rcases written with rfl | ⟨m, mh, written⟩
  · exact heap_after_used heap anchor _ _ (by omega)
  · obtain ⟨old, smaller, _⟩ := h.removed m mh
    have ap := unlink_links_apart heap member old (by omega) written
    unfold WriteApart at *
    omega

theorem history_header {mem : Bytes} {extent : Nat} {heap : Heap mem extent}
    {anchor : Block} {offset order : Nat} {history : List Merge}
    (h : History heap anchor offset order history)
    {b : Block} (member : b ∈ heap.blocks) (buddy : b.offset = buddyOffset offset order)
    (field : Nat) (hi : field + 4 ≤ 8) :
    readLE (applyWrites (prefixWrites heap anchor history) mem) (heap.start + b.offset + field) 4 =
      readLE mem (heap.start + b.offset + field) 4 := by
  apply read_unchanged
  intro w written
  simp only [prefixWrites, List.mem_cons, mergedWrites, List.mem_flatMap] at written
  rcases written with rfl | ⟨m, mh, written⟩
  · exact heap_after_used heap anchor _ _ (by omega)
  · obtain ⟨old, _, lo, hi⟩ := h.removed m mh
    obtain ⟨_, halves⟩ := buddy_pair h.aligned.aligned
    have different : b.offset ≠ m.removed := by
      have pos := blockBytes_pos order
      rcases halves with ⟨first, second⟩ | ⟨first, second⟩ <;> omega
    have ap := unlink_header_apart heap member old different written
    unfold WriteApart at *
    omega

end Quic.HeapFree
