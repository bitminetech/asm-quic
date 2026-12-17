import Reference.QuicStreamFree
import Proofs.QuicStreamDropTotal

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

theorem Links.front_eq (h : Links l m p xs) : readLE m p 8 = front xs := by
  cases h with
  | nil endLink => exact endLink
  | cons link _ _ _ _ => exact link

theorem Links.locate (h : Links l m p (xs ++ i :: ys)) :
    readLE m (incoming l p xs) 8 = i ∧ i < l.streams ∧
    readLE m (l.slot i + 4) 4 = 1 ∧ readLE m (l.slot i + 8) 8 = l.owner ∧
    Links l m (l.next i) ys := by
  induction xs generalizing p with
  | nil =>
    cases h with
    | cons link valid live owner tail => exact ⟨link, valid, live, owner, tail⟩
  | cons j rest ih =>
    cases h with
    | cons _ _ _ _ tail => exact ih tail

theorem Links.rebase {q : Nat} (h : Links l m p xs)
    (head : readLE out q 8 = front xs)
    (same : ∀ j ∈ xs, readLE out (l.slot j + 4) 4 = readLE m (l.slot j + 4) 4 ∧
      readLE out (l.slot j + 8) 8 = readLE m (l.slot j + 8) 8 ∧
      readLE out (l.next j) 8 = readLE m (l.next j) 8) :
    Links l out q xs := by
  induction h generalizing q with
  | nil => exact .nil head
  | @cons _ j rest _ valid live owner tail ih =>
    obtain ⟨used, conn, next⟩ := same j List.mem_cons_self
    exact .cons head valid (used.trans live) (conn.trans owner)
      (ih (next.trans tail.front_eq) (fun k hk => same k (List.mem_cons_of_mem _ hk)))

theorem Bounds.root_fit (h : Bounds l start) :
    fixedBytes ≤ l.root ∧ l.root + 8 ≤ l.table ∧ l.root % 8 = 0 := by
  have := h.ownerBound
  unfold fixedBytes Layout.root Layout.conn ConnAt.slotOffset ConnAt.tableOffset
    ConnAt.stride Layout.table StreamAt.tableOffset
  omega

theorem Bounds.slot_fit (h : Bounds l start) (valid : i < l.streams) :
    fixedBytes ≤ l.slot i ∧ l.slot i + 352 ≤ start ∧ l.slot i % 8 = 0 := by
  have high := h.extent
  unfold fixedBytes Layout.slot StreamAt.slotOffset Layout.table StreamAt.tableOffset
    StreamAt.stride at *
  omega

theorem Directory.slot {heap : Heap m n} (h : Directory l m heap.start) :
    StreamDrop.StreamSlot heap l.stream := by
  obtain ⟨_, valid, live, _, _⟩ := Links.locate h.links
  obtain ⟨lo, hi, align⟩ := h.bounds.slot_fit valid
  refine ⟨⟨l.index, ?_, ?_⟩, lo, hi, align, live⟩
  · change l.index < readLE m 936 8
    rw [h.header.streamCount]
    exact valid
  · change l.slot l.index = readLE m StreamAt.metadataOffset 8 + l.index * StreamAt.stride
    rw [h.header.streamTable]
    rfl

def Field (l : Layout) (p : Nat) := p = l.root ∨ ∃ j < l.streams, p = l.next j

theorem Field.fit (b : Bounds l start) (f : Field l p) :
    fixedBytes ≤ p ∧ p + 8 ≤ start ∧ p % 8 = 0 := by
  rcases f with rfl | ⟨j, valid, rfl⟩
  · have := b.root_fit
    have := b.extent
    omega
  · have := b.slot_fit valid
    unfold Layout.next
    omega

theorem Links.incoming_field (h : Links l m p (xs ++ ys)) (f : Field l p) :
    Field l (incoming l p xs) := by
  induction xs generalizing p with
  | nil => exact f
  | cons j rest ih =>
    cases h with
    | cons _ v _ _ tail => exact ih tail (Or.inr ⟨j, v, rfl⟩)

theorem Directory.bypass_field (h : Directory l m start) : Field l (bypass l).offset :=
  Links.incoming_field (xs := l.prior) (ys := l.index :: l.later) h.links (Or.inl rfl)

theorem Field.separate (b : Bounds l start) (f : Field l p) (j : Nat) :
    p + 8 ≤ l.slot j ∨ l.slot j + 16 ≤ p := by
  have root := b.root_fit
  rcases f with rfl | ⟨k, _, rfl⟩
  · unfold Layout.slot StreamAt.slotOffset
    omega
  · unfold Layout.next Layout.slot StreamAt.slotOffset StreamAt.stride
    omega

theorem Field.apart (b : Bounds l start) (f : Field l p) (j : Nat) (neq : p ≠ l.next j) :
    p + 8 ≤ l.next j ∨ l.next j + 8 ≤ p := by
  have root := b.root_fit
  rcases f with rfl | ⟨k, _, rfl⟩ <;>
    unfold Layout.next Layout.slot StreamAt.slotOffset StreamAt.stride at * <;> omega

end Quic.StreamFree
