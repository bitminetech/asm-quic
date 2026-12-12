import Expected.QuicHeapFreeContract
import Proofs.QuicHeapAllocReference

namespace Quic.HeapFree

open Quic.HeapAlloc

theorem zero_writes {mem : Bytes} {extent : Nat} (heap : Heap mem extent) :
    writes heap 0 = [] := by
  simp [writes]

theorem zero_after {mem : Bytes} {extent : Nat} (heap : Heap mem extent) :
    after heap 0 = mem := by
  simp [after, zero_writes]

theorem allocatedBlock_spec {mem : Bytes} {extent payload : Nat}
    {heap : Heap mem extent} {block : Block} (hit : allocatedBlock heap payload = some block) :
    block ∈ heap.blocks ∧ block.free = false ∧
      payload = payloadOffset heap.start block.offset := by
  refine ⟨List.mem_of_find?_eq_some hit, ?_⟩
  have found := List.find?_some hit
  simpa using found

theorem block_bounds {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {b : Block} (member : b ∈ heap.blocks) :
    b.offset % 8 = 0 ∧ heap.start + b.offset + 24 ≤ extent := by
  obtain ⟨lo, _, alignment, fits, _, _⟩ := heap.headers _ member
  have minimum := block_min lo
  have heapEnd := heap.containsHeap.2
  refine ⟨?_, by omega⟩
  rw [← Nat.mod_mod_of_dvd b.offset (Nat.dvd_of_mod_eq_zero (block_aligned lo)), alignment]

theorem allocatedBlock_pos {mem : Bytes} {extent payload : Nat}
    {heap : Heap mem extent} {b : Block} (hit : allocatedBlock heap payload = some b) :
    0 < payload ∧ payload + 8 ≤ extent := by
  obtain ⟨member, _, rfl⟩ := allocatedBlock_spec hit
  have low := heap.containsHeap.1
  have high := (block_bounds heap member).2
  unfold payloadOffset headerBytes fixedBytes at *
  omega

private theorem le_sum_of_mem {n : Nat} {xs : List Nat} (member : n ∈ xs) :
    n ≤ xs.sum := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih rest) (Nat.le_add_left _ _)

theorem release_used_fits {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {b : Block} (member : b ∈ heap.blocks) (allocated : b.free = false) :
    blockBytes b.order ≤ readLE mem heapUsedField 8 := by
  rw [heap.used]
  have count : blockBytes b.order ∈
      (heap.blocks.filterMap fun b => if b.free then none else some (blockBytes b.order)) :=
    List.mem_filterMap.mpr ⟨b, member, by simp [allocated]⟩
  exact le_sum_of_mem count

theorem neighbors_prev {blocks : List Nat} {offset prev : Nat}
    (eq : (neighbors blocks offset).1 = some prev) : prev ∈ blocks :=
  List.takeWhile_subset _ (List.mem_of_getLast? eq)

theorem neighbors_next {blocks : List Nat} {offset next : Nat}
    (eq : (neighbors blocks offset).2 = some next) : next ∈ blocks :=
  List.drop_subset _ _ (List.mem_of_head? eq)

theorem coalesce_orders {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (fuel offset order : Nat) :
    let r := coalesce heap fuel offset order
    order ≤ r.order ∧ r.order ≤ order + fuel ∧
    ∀ merge ∈ r.merges, order ≤ merge.order ∧ merge.order < r.order ∧
      ⟨merge.removed, merge.order, true⟩ ∈ heap.blocks := by
  induction fuel generalizing offset order with
  | zero =>
    simp [coalesce]
  | succ fuel ih =>
    simp only [coalesce]
    split
    · rename_i merged
      have member := List.contains_iff_mem.mp merged
      obtain ⟨lower, upper, steps⟩ := ih (min offset (buddyOffset offset order)) (order + 1)
      dsimp only
      refine ⟨by omega, by omega, ?_⟩
      intro merge mem
      rcases List.mem_cons.mp mem with eq | later
      · subst merge
        exact ⟨Nat.le_refl _, lower, member⟩
      · obtain ⟨lo, hi, mh⟩ := steps merge later
        exact ⟨by omega, hi, mh⟩
    · simp

theorem coalesce_count {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (fuel offset order : Nat) :
    let r := coalesce heap fuel offset order
    r.order = order + r.merges.length := by
  induction fuel generalizing offset order with
  | zero => rfl
  | succ fuel ih =>
    simp only [coalesce]
    split
    · simp only [List.length_cons]
      rw [ih]
      omega
    · simp


theorem coalesce_offset {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (fuel offset order : Nat) :
    let r := coalesce heap fuel offset order
    r.offset = offset ∨ ∃ merge ∈ r.merges, merge.removed = r.offset := by
  induction fuel generalizing offset order with
  | zero => exact Or.inl rfl
  | succ fuel ih =>
    simp only [coalesce]
    split
    · dsimp only
      rcases ih (min offset (buddyOffset offset order)) (order + 1) with eq | ⟨m, found, eq⟩
      · by_cases low : offset ≤ buddyOffset offset order
        · exact Or.inl (eq.trans (Nat.min_eq_left low))
        · have le : buddyOffset offset order ≤ offset := by omega
          exact Or.inr ⟨⟨order, buddyOffset offset order⟩, by simp,
            (Nat.min_eq_right le).symm.trans eq.symm⟩
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ found, eq⟩
    · exact Or.inl rfl

private theorem list_header_fits {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {offset k : Nat} (member : offset ∈ heap.freeList k) :
    heap.start + offset + 24 ≤ extent :=
  (block_bounds heap ((heap.listed k).2.2 offset member)).2

theorem unlink_fits {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {offset k : Nat} (member : ⟨offset, k, true⟩ ∈ heap.blocks)
    (w : Write) (written : w ∈ unlink heap.start k (heap.freeList k) offset) :
    w.offset + w.width ≤ extent := by
  have order := (heap.headers _ member).2.1
  change k ≤ heap.top at order
  have top := heap.maximum
  have head := head_fits (order := k) (by omega)
  have lower := heap.containsHeap.1
  have upper := heap.containsHeap.2
  have block := (block_bounds heap member).2
  change heap.start + offset + 24 ≤ extent at block
  rcases hp : (neighbors (heap.freeList k) offset).1 with _ | prev <;>
    rcases hn : (neighbors (heap.freeList k) offset).2 with _ | next <;>
    simp only [unlink, hp, hn, Option.elim, Option.toList, List.map_nil, List.map_cons,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at written
  · rcases written with eq | eq <;> subst w <;> dsimp <;> omega
  · have nextFit := list_header_fits heap (neighbors_next hn)
    rcases written with eq | eq | eq <;> subst w <;> dsimp <;> omega
  · have prevFit := list_header_fits heap (neighbors_prev hp)
    rcases written with eq | eq <;> subst w <;> dsimp <;> omega
  · have prevFit := list_header_fits heap (neighbors_prev hp)
    have nextFit := list_header_fits heap (neighbors_next hn)
    rcases written with eq | eq | eq <;> subst w <;> dsimp <;> omega

theorem push_fits {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {offset k : Nat} (order : k < 64) (block : heap.start + offset + 24 ≤ extent)
    (w : Write) (written : w ∈ push heap.start (heap.freeList k) offset k) :
    w.offset + w.width ≤ extent := by
  have head := head_fits order
  have lower := heap.containsHeap.1
  have upper := heap.containsHeap.2
  rcases h : (heap.freeList k).head? with _ | next <;>
    simp only [push, h, Option.toList, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at written
  · rcases written with eq | eq | eq | eq | eq <;> subst w <;> dsimp <;> omega
  · have nextFit := list_header_fits heap (List.mem_of_head? h)
    rcases written with eq | eq | eq | eq | eq | eq <;> subst w <;> dsimp <;> omega

theorem writes_fit {mem : Bytes} {extent payload : Nat} (heap : Heap mem extent)
    (w : Write) (written : w ∈ writes heap payload) : w.offset + w.width ≤ extent := by
  unfold writes at written
  split at written
  · simp at written
  split at written
  · simp at written
  · rename_i b hit
    obtain ⟨member, _, _⟩ := allocatedBlock_spec hit
    have order := (heap.headers _ member).2.1
    let r := coalesce heap (heap.top - b.order) b.offset b.order
    have ⟨_, upper, merges⟩ := coalesce_orders heap (heap.top - b.order) b.offset b.order
    change r.order ≤ b.order + (heap.top - b.order) at upper
    have top := heap.maximum
    change w ∈ [⟨heapUsedField, 8, readLE mem heapUsedField 8 - blockBytes b.order⟩] ++
      (r.merges.flatMap fun merge => unlink heap.start merge.order
        (heap.freeList merge.order) merge.removed) ++
      push heap.start (heap.freeList r.order) r.offset r.order at written
    rw [List.mem_append, List.mem_append, List.mem_singleton] at written
    rcases written with (rfl | removed) | final
    · have lower := heap.containsHeap.1
      have upper := heap.containsHeap.2
      simp [heapUsedField, fixedBytes] at lower ⊢
      omega
    · obtain ⟨merge, belongs, effect⟩ := List.mem_flatMap.mp removed
      exact unlink_fits heap (merges merge belongs).2.2 w effect
    · apply push_fits heap (show r.order < 64 by omega) _ w final
      rcases coalesce_offset heap (heap.top - b.order) b.offset b.order with eq | ⟨m, found, hm⟩
      · change r.offset = b.offset at eq
        rw [eq]
        exact (block_bounds heap member).2
      · change m.removed = r.offset at hm
        rw [← hm]
        exact (block_bounds heap (merges m found).2.2).2

end Quic.HeapFree
