import Proofs.QuicStreamAdvanceDrain
import Proofs.QuicStreamDropLoop

namespace Quic.StreamAdvance

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock allocatedBlock_spec)
open Quic.StreamDropRx (readLE_agree streamTableField streamCountField)
open Quic.StreamDrop (chain_cons_head)

variable {m u t : Bytes} {n s p : Nat} {h : Heap m n} {queue : List Nat}

/-- Only the mutable part of this slot may differ. -/
def Edit (s : Nat) (m u : Bytes) : Prop :=
  ∀ i, i < s + 8 ∨ s + streamBytes ≤ i → u i = m i

theorem Edit.trans (e : Edit s m u) (f : Edit s u t) : Edit s m t :=
  fun i hi => (f i hi).trans (e i hi)

theorem Edit.outside (e : Edit s m u) (slot : StreamSlot h s) (a w : Nat)
    (apart : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    readLE u a w = readLE m a w := by
  have := slot.outsideFixed
  have := slot.beforeHeap
  exact readLE_agree fun i hi => e _ (by omega)

def Edit.heap (e : Edit s m u) (h : Heap m n) (p : StreamSlot h s) : Heap u n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (e.outside p 0 8 (Or.inl (by decide))).trans h.sizeWord
  startWord := (e.outside p heapOffsetField 8 (Or.inl (by decide))).trans h.startWord
  size := (e.outside p heapSizeField 8 (Or.inl (by decide))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b member := by
    obtain ⟨minOrder, maxOrder, align, within, order, free⟩ := h.headers b member
    rw [e.outside p (h.start + b.offset) 4 (Or.inr (by omega)),
      e.outside p (h.start + b.offset + 4) 4 (Or.inr (by omega))]
    exact ⟨minOrder, maxOrder, align, within, order, free⟩
  used := (e.outside p heapUsedField 8 (Or.inl (by decide))).trans h.used
  listed := h.listed
  heads order bound :=
    (e.outside p (Quic.HeapAlloc.headField order) 8
      (Or.inl (Quic.HeapAlloc.head_fits bound))).trans (h.heads order bound)
  links order index off found := by
    rw [e.outside p (h.start + off + 8) 8 (Or.inr (by omega)),
      e.outside p (h.start + off + 16) 8 (Or.inr (by omega))]
    exact h.links order index off found


theorem Edit.slot (e : Edit s m u) (a : StreamSlot h s) : StreamSlot (e.heap h a) s := by
  refine ⟨?_, a.outsideFixed, a.beforeHeap, a.aligned, ?_⟩
  · rw [e.outside a streamTableField 8 (Or.inl (by decide)),
      e.outside a streamCountField 8 (Or.inl (by decide))]
    exact a.index
  · exact (readLE_agree (base := s+4) (other := s+4) (width := 4)
      (fun i hi => e _ (by omega))).trans a.live

theorem Edit.payload (e : Edit s m u) (a : StreamSlot h s)
    (pick : ∃ b, allocatedBlock h p = some b) (k : Nat) :
    readLE u (p+k) 8 = readLE m (p+k) 8 := by
  obtain ⟨b,found⟩ := pick
  have eq := (allocatedBlock_spec found).2.2
  unfold HeapFree.payloadOffset headerBytes at eq
  exact e.outside a _ _ (Or.inr (by omega))

theorem Edit.chain (e : Edit s m u) (a : StreamSlot h s)
    (c : Chain h s queue) (head : readLE u (StreamAdvance.headField s) 8 = first queue) :
    Chain (e.heap h a) s queue := by
  refine ⟨c.distinct,head,?_,c.allocated⟩
  intro i off hit
  rw [e.payload a (c.allocated off (List.mem_of_getElem? hit))]
  exact c.links i off hit

theorem pop_outside (s : Nat) (m : Bytes) (v : BitVec 64) (i : Nat)
    (outside : i < s + 112 ∨ s + 304 ≤ i) (hi : RangesRemove.count m (ranges s) ≤ 6) :
    pop s m v i = m i := by
  simp only [pop, RangesRemove.byteAfter, count_bump]
  have hr : i ≠ ranges s := by unfold ranges; omega
  have hs : ¬ (RangesRemove.slotAddress (ranges s) 0 ≤ i ∧
      i < RangesRemove.slotAddress (ranges s) (RangesRemove.count m (ranges s) - 1)) := by
    unfold RangesRemove.slotAddress
    unfold ranges at *
    omega
  have same : (bump s v).apply m i = m i := by
    simp only [bump, Write.apply, frontierField, if_neg (by omega : ¬ (s+112 ≤ i ∧ i < s+112+8))]
  simp only [if_neg hr, if_neg hs, same, ite_self]

theorem pop_edit {s : Nat} {m : Bytes} (v : BitVec 64)
    (hi : RangesRemove.count m (ranges s) ≤ 6) : Edit s m (pop s m v) := by
  intro i hi'
  apply pop_outside _ _ _ _ _ hi
  unfold streamBytes at hi'
  omega

theorem unlink_edit (s p : Nat) (m : Bytes) (rest : List Nat) :
    Edit s m (unlink s m p rest) := by
  intro i hi
  unfold streamBytes at hi
  simp only [unlink, clearTail, detach, advanceBase, baseField, StreamAdvance.headField, tailField]
  split <;> simp only [Write.apply] <;> repeat' first | rw [if_neg (by omega)] | rfl

theorem unlink_head {rest : List Nat} (c : Chain h s (p::rest)) :
    readLE (unlink s m p rest) (StreamAdvance.headField s) 8 = first rest := by
  have fit := StreamDrop.readLE_bound m (p + nextOffset) 8
  rw [(chain_cons_head c).2] at fit
  let shifted := (advanceBase s (boundary s m p)).apply m
  have eq : readLE ((detach s rest).apply shifted) (StreamAdvance.headField s) 8 = first rest :=
    (StreamDrop.read_write_eq shifted (detach s rest)).trans (Nat.mod_eq_of_lt fit)
  unfold unlink
  split
  · exact (StreamDrop.write_other _ (clearTail s) _ _ (Or.inr (by
      simp [clearTail, StreamAdvance.headField, tailField]))).trans eq
  · exact eq

end Quic.StreamAdvance
