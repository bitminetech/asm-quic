import Proofs.QuicStreamDropRxHeap

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

theorem detachedHead {m : Bytes} {n stream off : Nat} {rest : List Nat} {h : Heap m n}
    (chain : Chain h stream (off :: rest)) :
    readLE ((detach stream rest).apply m) (StreamDropRx.headField stream) 8 = first rest := by
  have read := (chain_cons_head chain).2
  have fit := readLE_bound m (off + nextOffset) 8
  rw [read] at fit
  exact (read_write_eq m (detach stream rest)).trans (Nat.mod_eq_of_lt fit)

theorem releasedTail {m : Bytes} {n stream off : Nat} {rest : List Nat}
    (h : Heap m n) (slot : StreamSlot h stream) (chain : Chain h stream (off :: rest))
    {a : Block} (pick : allocatedBlock (heapAfterDetach h slot rest) off = some a) :
    Chain (heapAfterRelease (heapAfterDetach h slot rest) pick) stream rest := by
  let h' := heapAfterDetach h slot rest
  have slot' : StreamSlot h' stream := detachedSlot h slot rest
  have remaining := List.nodup_cons.mp chain.distinct
  refine ⟨remaining.2, ?_, ?_, ?_⟩
  · have headEq := release_preserves_stream h' slot' pick
      (pos := StreamDropRx.headField stream) (width := 8)
      (by unfold StreamDropRx.headField streamBytes; omega)
    exact headEq.trans (detachedHead chain)
  · intro i p hit
    have oldHit : (off :: rest)[i + 1]? = some p := hit
    have mem : p ∈ rest := List.mem_of_getElem? hit
    have neq : p ≠ off := by intro eq; subst p; exact remaining.1 mem
    obtain ⟨b, found⟩ := chain.allocated p (List.mem_cons_of_mem _ mem)
    have fresh : allocatedBlock h' p = some b := found
    obtain ⟨bMem, bLive, pEq⟩ := allocatedBlock_spec fresh
    have notFirst : b ≠ a := by
      intro eq; subst b
      exact neq (pEq.trans (allocatedBlock_spec pick).2.2.symm)
    have bSize := block_min (h'.headers _ bMem).1
    have within : h'.start + b.offset ≤ p + nextOffset ∧
        p + nextOffset + 8 ≤ h'.start + b.offset + blockBytes b.order := by
      unfold payloadOffset headerBytes at pEq
      unfold nextOffset
      omega
    have unchanged := release_preserves_other_block h' pick bMem bLive notFirst _ 8 within
    rw [unchanged]
    have before : h.start ≤ p + nextOffset := by
      have lower := within.1
      change h.start + b.offset ≤ p + nextOffset at lower
      omega
    rw [detach_read slot rest (p + nextOffset) 8 (Or.inr before)]
    exact chain.links (i + 1) p oldHit
  · intro p mem
    have notOff : p ≠ off := by intro eq; subst p; exact remaining.1 mem
    obtain ⟨b, found⟩ := chain.allocated p (List.mem_cons_of_mem _ mem)
    exact (released_allocation h' pick).mpr ⟨notOff, b, found⟩

structure ReleaseResult {m : Bytes} {n stream : Nat} (h : Heap m n) (chain : List Nat)
    (writes : List Write) (final : Bytes) : Prop where
  contents : Releases n stream m chain writes final
  capacity : ∀ w ∈ writes, w.offset + w.width ≤ n
  head : readLE final (StreamDropRx.headField stream) 8 = 0
  allocator : ∃ updated : Heap final n,
    updated.start = h.start ∧ updated.top = h.top ∧
    ∀ off, (∃ b, allocatedBlock updated off = some b) ↔
      off ∉ chain ∧ ∃ b, allocatedBlock h off = some b

/-- The finite chain size is the induction measure. Each recursive call
    restores the complete allocator and preserves every still-owned link. -/
theorem release_all {m : Bytes} {n stream : Nat} (h : Heap m n) (slot : StreamSlot h stream)
    {chain : List Nat} (ownership : Chain h stream chain) :
    ∃ writes final, ReleaseResult h chain writes final (stream := stream) := by
  induction chain generalizing m with
  | nil =>
    exact ⟨[], m, ⟨.empty m, by simp, ownership.head,
      ⟨h, rfl, rfl, fun off => by simp⟩⟩⟩
  | cons off rest induction =>
    let detached := heapAfterDetach h slot rest
    obtain ⟨anchor, found⟩ := ownership.allocated off List.mem_cons_self
    have pick : allocatedBlock detached off = some anchor := found
    let next := heapAfterRelease detached pick
    let nextSlot := releasedSlot detached (detachedSlot h slot rest) pick
    have tail : Chain next stream rest := releasedTail h slot ownership pick
    obtain ⟨tailWrites, final, proved⟩ := induction next nextSlot tail
    refine ⟨detach stream rest :: (writes detached off ++ tailWrites), final, ?_⟩
    refine ⟨.cons detached ⟨anchor, pick⟩ proved.contents, ?_, proved.head, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | heapWrite | remaining
      · have lower := (head_bounds slot).2.1
        have high := h.containsHeap.2
        change StreamDropRx.headField stream + 8 ≤ n
        omega
      · exact writes_fit detached w heapWrite
      · exact proved.capacity w remaining
    · obtain ⟨updated, startEq, topEq, transfer⟩ := proved.allocator
      refine ⟨updated, startEq, topEq, ?_⟩
      intro p
      rw [transfer, released_allocation detached pick]
      have detachSame : (∃ b, allocatedBlock detached p = some b) ↔
          (∃ b, allocatedBlock h p = some b) := Iff.rfl
      rw [detachSame]
      simp only [List.mem_cons, not_or]
      constructor
      · rintro ⟨tail, different, still⟩
        exact ⟨⟨different, tail⟩, still⟩
      · rintro ⟨⟨different, tail⟩, still⟩
        exact ⟨tail, different, still⟩

theorem releases_apply {m final : Bytes} {n stream : Nat} {chain : List Nat} {ws : List Write}
    (cert : Releases n stream m chain ws final) :
    final = applyWrites ws m := by
  induction cert with
  | empty => rfl
  | cons heap _ _ ih =>
    rw [ih]
    simp [applyWrites, after, List.foldl_append]

end Quic.StreamDropRx
