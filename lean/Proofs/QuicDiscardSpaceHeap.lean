import Expected.QuicDiscardSpaceInput
import Proofs.QuicStreamDropRxWords
import Proofs.QuicDropSpaceRecordsReference

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (readLE_agree)
open Quic.DropSpaceRecords (Request ring)
variable {m u : Bytes} {n c : Nat} {q : Request}

/-- Only free blocks carry list pointers. An allocated block's first payload
    word may legitimately be changed by a caller. -/
def Metadata (h : Heap m n) (i : Nat) : Prop :=
  i < fixedBytes ∨ ∃ b ∈ h.blocks, h.start + b.offset ≤ i ∧
    i < h.start + b.offset + (if b.free then 24 else 8)

theorem metadata_in (h : Heap m n) {i} (hi : Metadata h i) : i < n := by
  rcases hi with hi | ⟨b,hb,_,hi⟩
  · have := h.containsHeap
    omega
  · have := (block_bounds h hb).2
    split at hi <;> omega

theorem metadata_apart (h : Heap m n) {off size i : Nat} (payload : Owns h off size)
    (hi : Metadata h i) : i < off ∨ off + size ≤ i := by
  obtain ⟨b,pick,fit⟩ := payload
  obtain ⟨member,live,address⟩ := allocatedBlock_spec pick
  unfold payloadOffset at address
  unfold headerBytes at address fit
  rcases hi with hi | ⟨d,hd,lo,hi⟩
  · have := h.containsHeap
    omega
  · by_cases eq : d = b
    · subst d
      rw [live] at hi
      simp only [Bool.false_eq_true, if_false] at hi
      omega
    · have := blocks_apart h hd member eq
      have minimum := block_min (h.headers d hd).1
      split at hi <;> omega

/-- Transport the partition and all list links through writes that leave
    exactly the bytes supporting their interpretation unchanged. -/
def carry (h : Heap m n) (keep : ∀ i, Metadata h i → u i = m i) : Heap u n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (readLE_agree (fun _ _ => keep _ (.inl (by unfold fixedBytes; omega)))).trans h.sizeWord
  startWord := (readLE_agree (fun _ _ => keep _ (.inl (by unfold fixedBytes heapOffsetField; omega)))).trans h.startWord
  size := (readLE_agree (fun _ _ => keep _ (.inl (by unfold fixedBytes heapSizeField; omega)))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b hb := by
    obtain ⟨lo,hi,align,fit,order,free⟩ := h.headers b hb
    refine ⟨lo,hi,align,fit,?_,?_⟩
    · refine Eq.trans (readLE_agree ?_) order
      intro j hj
      exact keep _ (.inr ⟨b,hb,by omega,by split <;> omega⟩)
    · refine Eq.trans (readLE_agree ?_) free
      intro j hj
      exact keep _ (.inr ⟨b,hb,by omega,by split <;> omega⟩)
  used := (readLE_agree (fun _ _ => keep _ (.inl (by unfold fixedBytes heapUsedField; omega)))).trans h.used
  listed := h.listed
  heads k hk := by
    have := head_fits hk
    refine Eq.trans (readLE_agree ?_) (h.heads k hk)
    intro i hi
    exact keep _ (.inl (by omega))
  links k j off pick := by
    have member := (h.listed k).2.2 off (List.mem_of_getElem? pick)
    obtain ⟨next,prev⟩ := h.links k j off pick
    constructor
    · refine Eq.trans (readLE_agree ?_) next
      intro i hi
      exact keep _ (.inr ⟨_,member,by dsimp; omega,by dsimp; omega⟩)
    · refine Eq.trans (readLE_agree ?_) prev
      intro i hi
      exact keep _ (.inr ⟨_,member,by dsimp; omega,by dsimp; omega⟩)

theorem Node.range (a : Node m n c) : fixedBytes ≤ c ∧ c + 2520 ≤ a.heap.start := by
  have room := a.room
  have pos := a.offset
  have bound := a.occupied
  unfold ConnAt.tableOffset ConnAt.stride at pos room
  unfold fixedBytes
  omega

theorem Node.apart (a : Node m n c) {i : Nat} (hi : Metadata a.heap i) :
    i < c ∨ c + 2520 ≤ i := by
  have limits := a.range
  rcases hi with hi | ⟨b,_,lo,_⟩ <;> omega

theorem mark_metadata (a : Node m n q.connection) {i : Nat} (hi : Metadata a.heap i) :
    mark m q i = m i := by
  have sep := a.apart hi
  have spaceFit := DropSpaceRecords.offsetWithinConnection q.space
  change DropSpaceRecords.spaceOffset q.space + 488 + 8 ≤ 2520 at spaceFit
  apply DropSpaceRecords.writeWord_outside
  unfold DropSpaceRecords.WordContains space
  omega

end Quic.DiscardSpace.Registered
