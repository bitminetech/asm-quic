import Expected.QuicRefAckedOutcome
import Proofs.QuicRefAckedLookup

namespace Quic.RefAcked.Registered
open Quic.HeapAlloc
open Quic.StreamDropRx (viewHeap readLE_agree)
variable {m u t : Bytes} {n : Nat} {p : Buffers}

def Retained (h : Heap m n) (u : Bytes) :=
  ∀ i, i < fixedBytes ∨ h.start ≤ i → u i = m i

theorem Retained.outside {h : Heap m n} (e : Retained h u) (a w : Nat)
    (apart : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    readLE u a w = readLE m a w :=
  readLE_agree fun i hi => e _ (by omega)

def Retained.heap {h : Heap m n} (e : Retained h u) : Heap u n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (e.outside 0 8 (Or.inl (by decide))).trans h.sizeWord
  startWord := (e.outside heapOffsetField 8 (Or.inl (by decide))).trans h.startWord
  size := (e.outside heapSizeField 8 (Or.inl (by decide))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b member := by
    obtain ⟨minOrder, maxOrder, align, within, order, free⟩ := h.headers b member
    rw [e.outside (h.start + b.offset) 4 (Or.inr (by omega)),
      e.outside (h.start + b.offset + 4) 4 (Or.inr (by omega))]
    exact ⟨minOrder, maxOrder, align, within, order, free⟩
  used := (e.outside heapUsedField 8 (Or.inl (by decide))).trans h.used
  listed := h.listed
  heads order bound :=
    (e.outside (Quic.HeapAlloc.headField order) 8
      (Or.inl (Quic.HeapAlloc.head_fits bound))).trans (h.heads order bound)
  links order index off found := by
    rw [e.outside (h.start + off + 8) 8 (Or.inr (by omega)),
      e.outside (h.start + off + 16) 8 (Or.inr (by omega))]
    exact h.links order index off found


theorem Input.slot_bounds (q : Input m p) (valid : q.key.index.toNat < q.key.count.toNat) :
    fixedBytes ≤ q.key.slotOffset.toNat ∧ q.key.slotOffset.toNat + 352 ≤ q.heap.start := by
  have pos : q.key.slotOffset.toNat = (RangesAdd.readWord (stateBytes m p) 928).toNat +
      q.key.index.toNat * 352 := (RefStream.selected_fits q.layout q.key.index valid).1
  have tab := q.layout.tablePosition
  have end_ := q.layout.tableExtent
  change q.key.index.toNat < (RangesAdd.readWord (stateBytes m p) 936).toNat at valid
  rw [q.boundary] at end_
  unfold StreamAt.tableOffset at tab
  unfold StreamAt.stride at end_
  unfold fixedBytes
  omega

theorem Input.retained (q : Input m p) (live : lookup (stateBytes m p) (refOffset m p).toNat ≠ 0) :
    Retained q.heap (resetSlot (stateBytes m p) (lookup (stateBytes m p) (refOffset m p).toNat).toNat) := by
  have value : lookup (stateBytes m p) (refOffset m p).toNat =
      if q.key.path = .live then q.key.slotOffset else 0 := lookup_path _ _
  rw [value] at live ⊢
  split at live
  next hit =>
    rw [if_pos hit]
    have valid : q.key.index.toNat < q.key.count.toNat := by
      by_cases valid : q.key.index.toNat < q.key.count.toNat
      · exact valid
      · simp [RefStream.Registered.Input.path,RefStream.path,valid] at hit
    have bounds := q.slot_bounds valid
    intro i outside
    simp only [resetSlot,StreamAdvance.flagsField,Write.apply]
    split
    · omega
    · rfl
  next => exact False.elim (live rfl)

theorem Outcome.kept (a : Input m p) (view : View p t u)
    (result : Result p.extent (refOffset m p).toNat (stateBytes m p) a.offsets [] u)
    (keep : Retained a.heap u) : Outcome a t := by
  refine ⟨[],u,by simp,by simp,result,view,viewHeap keep.heap view,rfl,rfl,?_⟩
  intro off
  exact ⟨fun x => ⟨by simp,x⟩,fun x => x.2⟩

end Quic.RefAcked.Registered
