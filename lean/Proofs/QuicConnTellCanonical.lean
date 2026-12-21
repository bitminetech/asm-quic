import Proofs.QuicStreamFreeShape
import Proofs.QuicStreamDropRxView

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.StreamFree (shape same_shape)
open Quic.StreamDropRx (viewHeap)

set_option maxHeartbeats 2000000

variable {m t : Bytes} {n : Nat}

theorem equalTop (h k : Heap m n) : h.top = k.top := by
  have eq : 2^h.top = 2^k.top := h.size.symm.trans k.size
  rcases Nat.lt_trichotomy h.top k.top with lt|same|gt
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)) eq)
  · exact same
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) gt)) eq.symm)

theorem sameBlock (h k : Heap m n) {a c : Block} (ha : a ∈ h.blocks) (hc : c ∈ k.blocks)
    (offset : a.offset = c.offset) : a = c := by
  have base := h.startWord.symm.trans k.startWord
  obtain ⟨_,_,_,_,order,free⟩ := h.headers a ha
  obtain ⟨_,_,_,_,order',free'⟩ := k.headers c hc
  rw [base,offset] at order free
  have size := order.symm.trans order'
  have flag := free.symm.trans free'
  cases a
  cases c
  simp only [Block.mk.injEq]
  refine ⟨offset,size,?_⟩
  split at flag <;> split at flag <;> simp_all

/-- The byte representation fixes the partition even when the two witnesses
    enumerate blocks in different orders. -/
theorem blockOfBytes (i : Nat) (h k : Heap m n) (a : Block)
    (ha : a ∈ h.blocks) (pos : a.offset = i) : a ∈ k.blocks := by
  induction i using Nat.strongRecOn generalizing h k a with
  | ind i ih =>
    have fit := (h.headers a ha).2.2.2.1
    have high := equalTop h k
    have wide : 0 < blockBytes a.order := Nat.pow_pos (by decide)
    obtain ⟨c,hc,cover,_⟩ := k.complete i (by rw [← high];omega)
    rcases Nat.eq_or_lt_of_le cover.1 with eq|lower
    · rw [sameBlock h k ha hc (pos.trans eq.symm)]
      exact hc
    · have old := ih c.offset lower k h c hc rfl
      obtain ⟨_,_,_,unique⟩ := h.complete i (by omega)
      have eq := (unique a ha ⟨by omega,by omega⟩).trans (unique c old cover).symm
      subst c
      omega

theorem offsetSmall (h : Heap m n) {order offset : Nat} (mem : offset ∈ h.freeList order) :
    offset < noBlock := by
  have fit := (h.headers _ ((h.listed order).2.2 _ mem)).2.2.2.1
  change offset + blockBytes order ≤ 2^h.top at fit
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show h.top ≤ 63 from Nat.le_of_lt_succ h.maximum)
  unfold noBlock
  omega

theorem sameLink (h k : Heap m n) (order i : Nat)
    (eq : link (h.freeList order)[i]? = link (k.freeList order)[i]?) :
    (h.freeList order)[i]? = (k.freeList order)[i]? := by
  cases left : (h.freeList order)[i]? <;> cases right : (k.freeList order)[i]? <;>
    rw [left,right] at eq
  · have := offsetSmall k (List.mem_of_getElem? right)
    simp [link] at eq
    omega
  · have := offsetSmall h (List.mem_of_getElem? left)
    simp [link] at eq
    omega
  · simpa [link] using eq

theorem listOfBytes (h k : Heap m n) (order : Nat) : h.freeList order = k.freeList order := by
  by_cases small : order < 64
  · apply List.ext_getElem?
    intro i
    induction i with
    | zero =>
      apply sameLink
      simpa only [List.head?_eq_getElem?] using (h.heads order small).symm.trans (k.heads order small)
    | succ i ih =>
      cases found : (h.freeList order)[i]? with
      | none =>
        have missing := ih.symm.trans found
        rw [List.getElem?_eq_none_iff] at found missing
        rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      | some off =>
        apply sameLink
        have val := (h.links _ _ _ found).1
        rw [h.startWord.symm.trans k.startWord] at val
        exact val.symm.trans (k.links _ _ _ (ih.symm.trans found)).1
  · have empty (g : Heap m n) : g.freeList order = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have fit := (g.headers _ ((g.listed order).2.2 _ hv)).2.1
      change order ≤ g.top at fit
      exact small (Nat.lt_of_le_of_lt fit g.maximum)
    rw [empty h,empty k]

theorem shapeOfBytes (h : Heap m n) (k : Heap t n) (eq : ∀ i < n, t i = m i) :
    shape h = shape k := by
  let a := viewHeap h eq
  change shape a = shape k
  exact same_shape.mpr ⟨a.startWord.symm.trans k.startWord,equalTop a k,
    fun b => ⟨fun hb => blockOfBytes _ a k b hb rfl,fun hb => blockOfBytes _ k a b hb rfl⟩,
    funext (listOfBytes a k)⟩

end Quic.ConnTell.Registered
