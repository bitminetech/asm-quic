import Proofs.QuicHeapFreeReference

namespace Quic.HeapFree

open Quic.HeapAlloc

private theorem split_member {l : List Nat} {x : Nat} (hit : x ∈ l) :
    ∃ before after, l = before ++ x :: after ∧ x ∉ before := by
  induction l with
  | nil => simp at hit
  | cons h t ih =>
    by_cases eq : h = x
    · exact ⟨[], t, by simp [eq]⟩
    · have hitTail := (List.mem_cons.mp hit).resolve_left (Ne.symm eq)
      obtain ⟨before, after, asSplit, notBefore⟩ := ih hitTail
      refine ⟨h :: before, after, ?_, ?_⟩
      · exact congrArg (h :: ·) asSplit
      · simp [Ne.symm eq, notBefore]

theorem neighbors_index {l : List Nat} {x : Nat} (hit : x ∈ l) :
    ∃ index, l[index]? = some x ∧
      neighbors l x = (if index = 0 then none else l[index - 1]?, l[index + 1]?) := by
  obtain ⟨before, after, split, notBefore⟩ := split_member hit
  let i := before.length
  have once : (before ++ x :: after).takeWhile (· != x) = before := by
    rw [List.takeWhile_append_of_pos]
    · simp
    · intro y hy
      have diff : y ≠ x := fun eq => notBefore (eq ▸ hy)
      simpa using diff
  have drop : (before ++ x :: after).drop (i + 1) = after := by
    simp [i, List.drop_length_add_append]
  have here : l[i]? = some x := by
    rw [split, List.getElem?_append_right (Nat.le_refl _)]
    simp
  refine ⟨i, here, ?_⟩
  have next : l[i + 1]? = after.head? := by
    rw [split, List.getElem?_append_right (by omega : before.length ≤ i + 1)]
    have idx : i + 1 - before.length = 1 := by simp [i]
    rw [idx]
    exact List.head?_eq_getElem?.symm
  have prev : (if i = 0 then none else l[i - 1]?) = before.getLast? := by
    by_cases empty : i = 0
    · have nil : before = [] := List.length_eq_zero_iff.mp empty
      simp [empty, nil]
    · have left : i - 1 < before.length := by dsimp [i] at *; omega
      rw [if_neg empty, split, List.getElem?_append_left left, List.getLast?_eq_getElem?]
  unfold neighbors
  rw [split]
  simp only [once]
  change (before.getLast?, ((before ++ x :: after).drop (i + 1)).head?) = _
  rw [drop, ← next, ← prev]
  rw [← split]

theorem link_neighbors {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {order offset : Nat} (member : ⟨offset, order, true⟩ ∈ heap.blocks) :
    let pair := neighbors (heap.freeList order) offset
    readLE mem (heap.start + offset + 8) 8 = link pair.2 ∧
    readLE mem (heap.start + offset + 16) 8 = link pair.1 := by
  have hit := (heap.listed order).2.1 _ member rfl rfl
  obtain ⟨index, atIndex, pairs⟩ := neighbors_index hit
  dsimp only
  rw [pairs]
  exact heap.links order index offset atIndex

end Quic.HeapFree
