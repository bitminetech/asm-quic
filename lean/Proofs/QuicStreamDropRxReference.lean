import Reference.QuicStreamDropRx
import Proofs.QuicHeapFreeReadFrame

namespace Quic.StreamDropRx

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

theorem detach_apart {m : Bytes} {n stream : Nat} {h : Heap m n}
    (p : StreamSlot h stream) (rest : List Nat) (a w : Nat)
    (separated : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    WriteApart (detach stream rest) a w := by
  have bounds := head_bounds p
  rcases separated with lo | hi
  · exact Or.inr (by simpa [detach] using Nat.le_trans lo bounds.1)
  · exact Or.inl (by simpa [detach] using Nat.le_trans bounds.2.1 hi)

theorem detach_read {m : Bytes} {n stream : Nat} {h : Heap m n}
    (p : StreamSlot h stream) (rest : List Nat) (a w : Nat)
    (separated : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    readLE ((detach stream rest).apply m) a w = readLE m a w := by
  apply read_unchanged [detach stream rest] m a w
  intro write hw
  simp only [List.mem_singleton] at hw
  subst write
  exact detach_apart p rest a w separated

/-- Advancing the receive list's head is disjoint from the heap partition
    and preserves each of the allocator's encoded invariants. -/
def heapAfterDetach {m : Bytes} {n stream : Nat} (h : Heap m n)
    (p : StreamSlot h stream) (rest : List Nat) :
    Heap ((detach stream rest).apply m) n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (detach_read p rest 0 8 (Or.inl (by decide))).trans h.sizeWord
  startWord := (detach_read p rest heapOffsetField 8 (Or.inl (by decide))).trans h.startWord
  size := (detach_read p rest heapSizeField 8 (Or.inl (by decide))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b member := by
    obtain ⟨minOrder, maxOrder, align, within, order, free⟩ := h.headers b member
    rw [detach_read p rest (h.start + b.offset) 4 (Or.inr (by omega)),
      detach_read p rest (h.start + b.offset + 4) 4 (Or.inr (by omega))]
    exact ⟨minOrder, maxOrder, align, within, order, free⟩
  used := (detach_read p rest heapUsedField 8 (Or.inl (by decide))).trans h.used
  listed := h.listed
  heads order bound :=
    (detach_read p rest (Quic.HeapAlloc.headField order) 8
      (Or.inl (Quic.HeapAlloc.head_fits bound))).trans (h.heads order bound)
  links order index off found := by
    rw [detach_read p rest (h.start + off + 8) 8 (Or.inr (by omega)),
      detach_read p rest (h.start + off + 16) 8 (Or.inr (by omega))]
    exact h.links order index off found

theorem detach_allocated {m : Bytes} {n stream off : Nat} (h : Heap m n)
    (p : StreamSlot h stream) (rest : List Nat) :
    allocatedBlock (heapAfterDetach h p rest) off = allocatedBlock h off := rfl

end Quic.StreamDropRx
