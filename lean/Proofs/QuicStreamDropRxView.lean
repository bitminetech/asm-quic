import Proofs.QuicStreamDropRxLoop

namespace Quic.StreamDropRx

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock block_bounds)

theorem view_read {original actual : Bytes} {extent at_ width : Nat}
    (view : ∀ i < extent, actual i = original i) (fit : at_ + width ≤ extent) :
    readLE actual at_ width = readLE original at_ width :=
  readLE_agree fun j hj => view _ (by omega)

/-- Reindex an allocator witness after a write outside its extent. -/
def viewHeap {original actual : Bytes} {extent : Nat} (h : Heap original extent)
    (view : ∀ i < extent, actual i = original i) : Heap actual extent where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (view_read view (at_ := 0) (width := 8) (by have := h.containsHeap; unfold fixedBytes at *; omega)).trans h.sizeWord
  startWord := (view_read view (at_ := heapOffsetField) (width := 8) (by
    have := h.containsHeap
    unfold fixedBytes heapOffsetField at *
    omega)).trans h.startWord
  size := (view_read view (at_ := heapSizeField) (width := 8) (by
    have := h.containsHeap
    unfold fixedBytes heapSizeField at *
    omega)).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b member := by
    have fit := (block_bounds h member).2
    change _ ∧ _ ∧ _ ∧ _ ∧ readLE actual (h.start + b.offset) 4 = _ ∧
      readLE actual (h.start + b.offset + 4) 4 = _
    rw [view_read view (by omega), view_read view (by omega)]
    exact h.headers b member
  used := (view_read view (at_ := heapUsedField) (width := 8) (by
    have := h.containsHeap
    unfold fixedBytes heapUsedField at *
    omega)).trans h.used
  listed := h.listed
  heads order bound := by
    have fit := head_fits bound
    have extentFits := h.containsHeap
    change readLE actual (Quic.HeapAlloc.headField order) 8 = _
    rw [view_read view (by omega)]
    exact h.heads order bound
  links order index off found := by
    have member := (h.listed order).2.2 off (List.mem_of_getElem? found)
    have fit := (block_bounds h member).2
    change readLE actual (h.start + off + 8) 8 = _ ∧
      readLE actual (h.start + off + 16) 8 = _
    change h.start + off + 24 ≤ extent at fit
    rw [view_read view (by omega), view_read view (by omega)]
    exact h.links order index off found

theorem view_allocated {original actual : Bytes} {extent off : Nat} (h : Heap original extent)
    (view : ∀ i < extent, actual i = original i) :
    allocatedBlock (viewHeap h view) off = allocatedBlock h off := rfl

theorem viewSlot {original actual : Bytes} {extent stream : Nat} {h : Heap original extent}
    (view : ∀ i < extent, actual i = original i) (slot : StreamSlot h stream) :
    StreamSlot (viewHeap h view) stream := by
  have fixed := h.containsHeap
  have within := slot.beforeHeap
  refine ⟨?_, slot.outsideFixed, slot.beforeHeap, slot.aligned, ?_⟩
  · rw [view_read view (at_ := streamCountField) (width := 8) (by
      unfold fixedBytes streamCountField at *
      omega), view_read view (at_ := streamTableField) (width := 8) (by
      unfold fixedBytes streamTableField at *
      omega)]
    exact slot.index
  · rw [view_read view (at_ := stream + 4) (width := 4) (by unfold streamBytes at within; omega)]
    exact slot.live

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

theorem apply_view {original actual : Bytes} {extent : Nat}
    (view : ∀ i < extent, actual i = original i) (w : Write) :
    ∀ i < extent, w.apply actual i = w.apply original i := by
  intro i hi
  unfold Write.apply
  split
  · rfl
  · exact view i hi

theorem fold_view {original actual : Bytes} {extent : Nat}
    (view : ∀ i < extent, actual i = original i) (writes : List Write) :
    ∀ i < extent, Quic.HeapFree.applyWrites writes actual i =
      Quic.HeapFree.applyWrites writes original i := by
  induction writes generalizing original actual with
  | nil => exact view
  | cons w ws ih => exact ih (apply_view view w)

theorem viewCoalesce {original actual : Bytes} {extent : Nat} (h : Heap original extent)
    (view : ∀ i < extent, actual i = original i) (fuel offset order : Nat) :
    Quic.HeapFree.coalesce (viewHeap h view) fuel offset order =
      Quic.HeapFree.coalesce h fuel offset order := by
  induction fuel generalizing offset order with
  | zero => rfl
  | succ k ih =>
    unfold Quic.HeapFree.coalesce
    change (if h.blocks.contains _ then _ else _) = (if h.blocks.contains _ then _ else _)
    split
    · rw [ih]
    · rfl

theorem viewWrites {original actual : Bytes} {extent : Nat} (h : Heap original extent)
    (view : ∀ i < extent, actual i = original i) (off : Nat) :
    Quic.HeapFree.writes (viewHeap h view) off = Quic.HeapFree.writes h off := by
  unfold Quic.HeapFree.writes
  simp only [view_allocated, viewCoalesce]
  split
  · rfl
  · split
    · rfl
    · have fixed := h.containsHeap
      rw [view_read view (at_ := heapUsedField) (width := 8) (by
        unfold fixedBytes heapUsedField at *
        omega)]
      rfl

theorem viewAfter {original actual : Bytes} {extent : Nat} (h : Heap original extent)
    (view : ∀ i < extent, actual i = original i) (off : Nat) :
    ∀ i < extent, Quic.HeapFree.after (viewHeap h view) off i = Quic.HeapFree.after h off i := by
  unfold Quic.HeapFree.after
  rw [viewWrites]
  exact fold_view view _

end Quic.StreamDropRx
