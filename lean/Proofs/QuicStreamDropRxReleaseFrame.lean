import Proofs.QuicStreamDropRxReference
import Proofs.QuicStreamDropRxWords
import Proofs.QuicStreamDropRxPartition

namespace Quic.StreamDropRx

open Quic.HeapAlloc
open Quic.HeapFree

def InBlock (start : Nat) (b : Block) (w : Write) : Prop :=
  start + b.offset ≤ w.offset ∧ w.offset + w.width ≤ start + b.offset + blockBytes b.order

theorem in_header {m : Bytes} {n start : Nat} {h : Heap m n} {b : Block}
    (member : b ∈ h.blocks) {w : Write}
    (inside : start + b.offset ≤ w.offset ∧ w.offset + w.width ≤ start + b.offset + 24) :
    InBlock start b w := by
  have lo := block_min (h.headers b member).1
  exact ⟨inside.1, by omega⟩

theorem push_location {start : Nat} {bs : List Nat} {base order : Nat} {w : Write}
    (mem : w ∈ push start bs base order) :
    w.offset = Quic.HeapAlloc.headField order ∧ w.width = 8 ∨
      (start + base ≤ w.offset ∧ w.offset + w.width ≤ start + base + 24) ∨
      ∃ old ∈ bs, w.offset = start + old + 16 ∧ w.width = 8 := by
  rcases he : bs.head? with _ | old
  · simp only [push, he, Option.toList, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · have found := List.mem_of_head? he
    simp only [push, he, Option.toList, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inr ⟨old, found, rfl, rfl⟩) |
      (right; left; dsimp; omega)

theorem release_location {m : Bytes} {n payload : Nat} (heap : Heap m n)
    {anchor : Block} (pick : allocatedBlock heap payload = some anchor) {w : Write}
    (written : w ∈ writes heap payload) :
    (heapUsedField ≤ w.offset ∧ w.offset + w.width ≤ fixedBytes) ∨
      ∃ b ∈ heap.blocks, (b = anchor ∨ b.free = true) ∧ InBlock heap.start b w := by
  obtain ⟨belongs, _, _⟩ := allocatedBlock_spec pick
  have nonzero : payload ≠ 0 := Nat.ne_of_gt (allocatedBlock_pos pick).1
  simp only [writes, nonzero, if_false, pick, List.mem_append, List.mem_singleton] at written
  let rel := coalesce heap (heap.top - anchor.order) anchor.offset anchor.order
  have anchorOrder := (heap.headers anchor belongs).2.1
  have caps := coalesce_orders heap (heap.top - anchor.order) anchor.offset anchor.order
  have up : rel.order ≤ anchor.order + (heap.top - anchor.order) := caps.2.1
  have top := heap.maximum
  have bound : rel.order < 64 := by omega
  have asHead {k : Nat} (r : k < 64) (o : w.offset = Quic.HeapAlloc.headField k)
      (wi : w.width = 8) : heapUsedField ≤ w.offset ∧ w.offset + w.width ≤ fixedBytes := by
    have fit := Quic.HeapAlloc.head_fits r
    rw [o, wi]
    exact ⟨by unfold heapUsedField Quic.HeapAlloc.headField; omega, fit⟩
  rcases written with (rfl | unlinked) | pushed
  · exact Or.inl (show heapUsedField ≤ heapUsedField ∧ heapUsedField + 8 ≤ fixedBytes from by decide)
  · obtain ⟨merge, mm, writeMem⟩ := List.mem_flatMap.mp unlinked
    have hg := caps.2.2 merge mm
    have mergeBound : merge.order < 64 := by have h := hg.2.1; omega
    cases unlink_location writeMem with
    | head addr width => exact Or.inl (asHead mergeBound addr width)
    | next p mem addr width =>
      have own := (heap.listed merge.order).2.2 p mem
      exact Or.inr ⟨_, own, Or.inr rfl, in_header own (by simp [addr, width])⟩
    | prev p mem addr width =>
      have own := (heap.listed merge.order).2.2 p mem
      exact Or.inr ⟨_, own, Or.inr rfl, in_header own (by simp [addr, width])⟩
    | flag addr width =>
      exact Or.inr ⟨_, hg.2.2, Or.inr rfl, in_header hg.2.2 (by simp [addr, width])⟩
  · rcases push_location pushed with ⟨addr, width⟩ | inDest | ⟨old, mem, addr, width⟩
    · exact Or.inl (asHead bound addr width)
    · rcases coalesce_offset heap (heap.top - anchor.order) anchor.offset anchor.order with eq | ⟨x, member, eq⟩
      · change rel.offset = anchor.offset at eq
        exact Or.inr ⟨anchor, belongs, Or.inl rfl, in_header belongs (eq ▸ inDest)⟩
      · change x.removed = rel.offset at eq
        have hit := (caps.2.2 x member).2.2
        exact Or.inr ⟨_, hit, Or.inr rfl, in_header hit (eq.symm ▸ inDest)⟩
    · have own := (heap.listed rel.order).2.2 old mem
      exact Or.inr ⟨_, own, Or.inr rfl, in_header own (by simp [addr, width])⟩

theorem release_preserves_other_block {m : Bytes} {n payload : Nat} (heap : Heap m n)
    {anchor other : Block} (pick : allocatedBlock heap payload = some anchor)
    (member : other ∈ heap.blocks) (allocated : other.free = false) (different : other ≠ anchor)
    (pos width : Nat)
    (within : heap.start + other.offset ≤ pos ∧
      pos + width ≤ heap.start + other.offset + blockBytes other.order) :
    readLE (after heap payload) pos width = readLE m pos width := by
  apply read_unchanged
  intro w hw
  rcases release_location heap pick hw with small | ⟨b, hb, which, use⟩
  · have lo := heap.containsHeap.1
    exact Or.inl (by omega)
  · have ne : b ≠ other := by
      intro eq
      subst b
      rcases which with rfl | contradiction
      · exact different rfl
      · simp [allocated] at contradiction
    rcases blocks_apart heap hb member ne with left | right
    · exact Or.inl (by unfold InBlock at use; omega)
    · exact Or.inr (by unfold InBlock at use; omega)

theorem release_preserves_stream {m : Bytes} {n stream payload pos width : Nat}
    (heap : Heap m n) (slot : StreamSlot heap stream)
    {anchor : Block} (pick : allocatedBlock heap payload = some anchor)
    (within : stream ≤ pos ∧ pos + width ≤ stream + streamBytes) :
    readLE (after heap payload) pos width = readLE m pos width := by
  apply read_unchanged
  intro w hw
  have hlo := slot.outsideFixed
  have hhi := slot.beforeHeap
  rcases release_location heap pick hw with small | ⟨b, _, _, use⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by unfold InBlock at use; omega)

end Quic.StreamDropRx
