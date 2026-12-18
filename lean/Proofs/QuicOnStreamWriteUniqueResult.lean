import Proofs.QuicRecordGoneOwnership
import Expected.QuicOnStreamWriteMachine

namespace Quic.OnStreamWrite.Registered
open Quic.HeapAlloc Quic.HeapFree
open Quic.RecordGone.Registered (same_partition)
set_option maxHeartbeats 600000

variable {m : Bytes} {n : Nat}
attribute [local irreducible] readLE

theorem offset_distinct (a : Heap m n) {order j v : Nat}
    (hit : (a.freeList order)[j]? = some v) : v ≠ noBlock := by
  have fit := (block_bounds a ((a.listed order).2.2 _ (List.mem_of_getElem? hit))).2
  have bound := StreamDropRx.readLE_bound m 0 8
  rw [a.sizeWord] at bound
  change a.start + v + 24 ≤ n at fit
  unfold noBlock
  omega

theorem list_order (a : Heap m n) {order j v : Nat}
    (hit : (a.freeList order)[j]? = some v) : order < 64 :=
  Nat.lt_of_le_of_lt (a.headers _ ((a.listed order).2.2 _ (List.mem_of_getElem? hit))).2.1 a.maximum

theorem lists_agree (a b : Heap m n) : a.freeList = b.freeList := by
  have start := a.startWord.symm.trans b.startWord
  funext order
  apply List.ext_getElem?
  intro j
  induction j with
  | zero =>
    by_cases ok : order < 64
    · have heads := (a.heads order ok).symm.trans (b.heads order ok)
      rw [List.head?_eq_getElem?,List.head?_eq_getElem?] at heads
      cases x : (a.freeList order)[0]? <;> cases y : (b.freeList order)[0]? <;>
        simp [x,y,link] at heads ⊢
      · exact offset_distinct b y heads.symm
      · exact offset_distinct a x heads
      · exact heads
    · cases x : (a.freeList order)[0]? <;> cases y : (b.freeList order)[0]?
      · rfl
      · exact (ok (list_order b y)).elim
      · exact (ok (list_order a x)).elim
      · exact (ok (list_order a x)).elim
  | succ j ih =>
    cases hx : (a.freeList order)[j]? with
    | none =>
      have hy := ih.symm.trans hx
      exact (List.getElem?_eq_none (Nat.le_succ_of_le (List.getElem?_eq_none_iff.mp hx))).trans
        (List.getElem?_eq_none (Nat.le_succ_of_le (List.getElem?_eq_none_iff.mp hy))).symm
    | some v =>
      have left := (a.links order j v hx).1
      have right := (b.links order j v (ih.symm.trans hx)).1
      rw [start] at left
      have eq := left.symm.trans right
      cases x : (a.freeList order)[j+1]? <;> cases y : (b.freeList order)[j+1]? <;>
        simp [x,y,link] at eq ⊢
      · exact offset_distinct b y eq.symm
      · exact offset_distinct a x eq
      · exact eq

theorem merges_agree (a b : Heap m n) (fuel off order : Nat) :
    coalesce a fuel off order = coalesce b fuel off order := by
  induction fuel generalizing off order with
  | zero => rfl
  | succ d ih =>
    have mem (x : Block) : x ∈ a.blocks ↔ x ∈ b.blocks :=
      ⟨same_partition a b,same_partition b a⟩
    simp only [coalesce,List.contains_iff_mem,mem,ih]

theorem release_agrees (a b : Heap m n) {off : Nat}
    (left : ∃ x, allocatedBlock a off = some x) (right : ∃ x, allocatedBlock b off = some x) :
    after a off = after b off := by
  obtain ⟨x,hx⟩ := left
  obtain ⟨y,hy⟩ := right
  obtain ⟨member,_,ptr⟩ := allocatedBlock_spec hx
  obtain ⟨other,_,ptr'⟩ := allocatedBlock_spec hy
  have start := a.startWord.symm.trans b.startWord
  have top : a.top = b.top := (Nat.pow_right_inj (by decide : 1 < 2)).mp (a.size.symm.trans b.size)
  have eq : x.offset = y.offset := by
    unfold payloadOffset at ptr ptr'
    omega
  have fit := (a.headers _ member).2.2.2.1
  have pos : 0 < blockBytes x.order := Nat.two_pow_pos _
  obtain ⟨_,_,_,unique⟩ := a.complete x.offset (by omega)
  have same := (unique x member ⟨Nat.le_refl _,by omega⟩).trans
    (unique y (same_partition b a other) ⟨by omega,by have : 0 < blockBytes y.order := Nat.two_pow_pos _;omega⟩).symm
  subst y
  simp only [after,writes,hx,hy,start,top,merges_agree a b,lists_agree a b]

theorem streamDrop_unique {slot : Nat} {xs : List Nat} {ws rs : List Write} {u v : Bytes}
    (h : StreamDrop.Releases n slot m xs ws u) (k : StreamDrop.Releases n slot m xs rs v) : u = v := by
  induction h generalizing rs v with
  | empty => cases k; rfl
  | cons heap owned _ ih =>
    cases k with
    | cons other right tail =>
      rw [← release_agrees heap other owned right] at tail
      exact ih tail

theorem streamDropRx_unique {slot : Nat} {xs : List Nat} {ws rs : List Write} {u v : Bytes}
    (h : StreamDropRx.Releases n slot m xs ws u) (k : StreamDropRx.Releases n slot m xs rs v) : u = v := by
  induction h generalizing rs v with
  | empty => cases k; rfl
  | cons heap owned _ ih =>
    cases k with
    | cons other right tail =>
      rw [← release_agrees heap other owned right] at tail
      exact ih tail

theorem result_unique {x : Input} {u v : Bytes}
    (h : x.Result u) (k : x.Result v) : u = v := by
  unfold Input.Result at h k
  split at h <;> rename_i ig
  · rw [if_pos ig] at k; exact h.trans k.symm
  rw [if_neg ig] at k
  split at h <;> rename_i fits
  · rw [if_pos fits] at k; exact h.trans k.symm
  rw [if_neg fits] at k
  unfold StreamResetLocal.Result at h k
  split at h <;> rename_i reset
  · rw [if_pos reset] at k; exact h.trans k.symm
  rw [if_neg reset] at k
  obtain ⟨ws,mid,left,_,endL⟩ := h
  obtain ⟨rs,other,right,_,endR⟩ := k
  rw [← streamDrop_unique left right] at endR
  split at endL <;> rename_i done
  · rw [if_pos done] at endR
    obtain ⟨_,l,_⟩ := endL
    obtain ⟨_,r,_⟩ := endR
    exact streamDropRx_unique l r
  · rw [if_neg done] at endR; exact endL.trans endR.symm

end Quic.OnStreamWrite.Registered
