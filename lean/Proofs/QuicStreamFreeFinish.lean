import Proofs.QuicStreamFreePreserve
import Proofs.QuicStreamFreeSplice

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

theorem edit_read (h : Heap m n) {wrt : Write}
    (ok : fixedBytes ≤ wrt.offset ∧ wrt.offset + wrt.width ≤ h.start) (a w : Nat)
    (outside : a + w ≤ fixedBytes ∨ h.start ≤ a) :
    readLE (wrt.apply m) a w = readLE m a w :=
  write_other m wrt a w (by unfold WriteApart; omega)

/-- Connection and stream table writes leave the entire heap encoding intact. -/
def heapAfterEdit {m : Bytes} {n : Nat} (h : Heap m n)
    {wrt : Write} (ok : fixedBytes ≤ wrt.offset ∧ wrt.offset + wrt.width ≤ h.start) :
    Heap ((wrt).apply m) n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (edit_read h ok 0 8 (Or.inl (by decide))).trans h.sizeWord
  startWord := (edit_read h ok heapOffsetField 8 (Or.inl (by decide))).trans h.startWord
  size := (edit_read h ok heapSizeField 8 (Or.inl (by decide))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b member := by
    obtain ⟨minOrder, maxOrder, align, within, order, free⟩ := h.headers b member
    rw [edit_read h ok (h.start + b.offset) 4 (Or.inr (by omega)),
      edit_read h ok (h.start + b.offset + 4) 4 (Or.inr (by omega))]
    exact ⟨minOrder, maxOrder, align, within, order, free⟩
  used := (edit_read h ok heapUsedField 8 (Or.inl (by decide))).trans h.used
  listed := h.listed
  heads order bound :=
    (edit_read h ok (Quic.HeapAlloc.headField order) 8
      (Or.inl (Quic.HeapAlloc.head_fits bound))).trans (h.heads order bound)
  links order index off found := by
    rw [edit_read h ok (h.start + off + 8) 8 (Or.inr (by omega)),
      edit_read h ok (h.start + off + 16) 8 (Or.inr (by omega))]
    exact h.links order index off found


theorem Directory.edits (d : Directory l m start) :
    (fixedBytes ≤ (bypass l).offset ∧ (bypass l).offset + (bypass l).width ≤ start) ∧
    (fixedBytes ≤ (clear l).offset ∧ (clear l).offset + (clear l).width ≤ start) := by
  have f := d.bypass_field.fit d.bounds
  have h := d.bounds.slot_fit (Links.locate d.links).2.1
  exact ⟨⟨f.1, f.2.1⟩, by simp only [clear, Layout.stream]; omega⟩

def heapAfterFinish (h : Heap m n) (d : Directory l m h.start) : Heap (finish l m) n :=
  heapAfterEdit (heapAfterEdit h d.edits.1) d.edits.2

theorem erase_member (unique : (xs ++ i :: ys).Nodup) :
    (xs ++ ys).Nodup ∧ i ∉ xs ++ ys := by
  induction xs with
  | nil => exact ⟨(List.nodup_cons.mp unique).2, (List.nodup_cons.mp unique).1⟩
  | cons j rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    obtain ⟨unique', removed⟩ := ih tail
    change j ∉ rest ++ i :: ys at absent
    simp only [List.mem_append, List.mem_cons, not_or] at absent
    refine ⟨List.nodup_cons.mpr ⟨?_, unique'⟩, ?_⟩
    · exact fun mem => (List.mem_append.mp mem).elim absent.1 absent.2.2
    · exact fun mem => (List.mem_cons.mp mem).elim (Ne.symm absent.2.1) removed

theorem Directory.survives (d : Directory l m start) : Survives l m (finish l m) := by
  have root := d.bounds.root_fit
  have table : l.table ≤ l.stream := by
    unfold Layout.stream Layout.slot StreamAt.slotOffset
    omega
  have protect (a w : Nat) (lo : a + w ≤ l.root) : readLE (finish l m) a w = readLE m a w := by
    unfold finish
    rw [write_other _ (clear l) _ _ (Or.inr (by simp only [clear]; omega))]
    apply write_other
    right
    rcases d.bypass_field with eq | ⟨j, _, eq⟩
    · rw [eq]; exact lo
    · rw [eq]; unfold Layout.next Layout.slot StreamAt.slotOffset; omega
  have survive := d.splice
  have erase := erase_member (xs := l.prior) (ys := l.later) (i := l.index) d.unique
  have same := d.bypass_field.separate d.bounds l.index
  change (bypass l).offset + 8 ≤ l.stream ∨ l.stream + 16 ≤ (bypass l).offset at same
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, erase.1, erase.2, survive.rebase ?_ ?_, ?_, ?_⟩
  · exact (protect _ _ (by unfold fixedBytes ConnAt.metadataOffset at *; omega)).trans d.header.connTable
  · exact (protect _ _ (by unfold fixedBytes at *; omega)).trans d.header.connCount
  · exact (protect _ _ (by unfold fixedBytes StreamAt.metadataOffset at *; omega)).trans d.header.streamTable
  · exact (protect _ _ (by unfold fixedBytes at *; omega)).trans d.header.streamCount
  · exact (protect _ _ (by unfold Layout.root; omega)).trans d.header.live
  · exact (write_other _ (clear l) _ _ (Or.inr (by simp only [clear]; omega))).trans survive.front_eq
  · intro j hj
    have diff : j ≠ l.index := by intro eq; subst j; exact erase.2 hj
    refine ⟨write_other _ (clear l) _ _ ?_, write_other _ (clear l) _ _ ?_, write_other _ (clear l) _ _ ?_⟩
    all_goals simp only [WriteApart, clear, Layout.stream, Layout.next, Layout.slot,
      StreamAt.slotOffset, StreamAt.stride]; omega
  · unfold finish
    rw [write_other _ (clear l) _ _ (Or.inr (by simp [clear]))]
    exact write_other _ (bypass l) _ _ (by unfold WriteApart; change _ + 8 ≤ _ ∨ _; omega)
  · exact (read_write_eq _ (clear l)).trans (by simp [clear])

end Quic.StreamFree
