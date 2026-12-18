import Proofs.QuicOnStopSendingBridge

namespace Quic.OnStopSending

open Quic.HeapAlloc Quic.HeapFree
open Quic.PeerStream.Registered (Agree)

variable {x y : Bytes} {n : Nat} {a b : Block}

theorem space (h : Heap x n) : fixedBytes ≤ n :=
  Nat.le_trans h.containsHeap.1 (Nat.le_trans (Nat.le_add_right _ _) h.containsHeap.2)

theorem heapCoords (h : Heap x n) (d : Heap y n) (same : Agree n x y) :
    h.start = d.start ∧ h.top = d.top := by
  have room := space h
  have start := same.read (k := heapOffsetField) (w := 8) (Nat.le_trans (by decide) room)
  have size := same.read (k := heapSizeField) (w := 8) (Nat.le_trans (by decide) room)
  rw [h.startWord,d.startWord] at start
  rw [h.size,d.size] at size
  refine ⟨start,?_⟩
  unfold blockBytes at size
  have less {i j : Nat} (lt : i < j) : 2^i < 2^j := Nat.pow_lt_pow_right (by decide) lt
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun g => (Nat.ne_of_lt (less g)) size.symm))
    (Nat.le_of_not_lt (fun g => (Nat.ne_of_lt (less g)) size))

theorem header (h : Heap x n) (d : Heap y n) (same : Agree n x y)
    (left : a ∈ h.blocks) (right : b ∈ d.blocks) (addr : a.offset = b.offset) : a = b := by
  obtain ⟨lo,_,_,fit,order,free⟩ := h.headers _ left
  obtain ⟨_,_,_,_,order',free'⟩ := d.headers _ right
  have enough : 8 ≤ blockBytes a.order :=
    Nat.le_trans (show 8 ≤ blockBytes minimumOrder by decide) (Nat.pow_le_pow_right (by decide) lo)
  have := h.containsHeap.2
  rw [same.read (k := h.start+a.offset) (w := 4) (by omega),
    (heapCoords h d same).1,addr,order'] at order
  rw [same.read (k := h.start+a.offset+4) (w := 4) (by omega),
    (heapCoords h d same).1,addr,free'] at free
  have eq : a.free = b.free := by cases aa : a.free <;> cases bb : b.free <;> simp_all
  cases a; cases b; simp_all

theorem members (h : Heap x n) (d : Heap y n) (same : Agree n x y) (a : Block) :
    a ∈ h.blocks → a ∈ d.blocks := by
  have top := (heapCoords h d same).2
  suffices ∀ k, ∀ b : Block, b.offset = k → b ∈ h.blocks → b ∈ d.blocks from this _ a rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b addr mb
    have fit := (h.headers b mb).2.2.2.1
    have pos : 0 < blockBytes b.order := Nat.two_pow_pos _
    obtain ⟨c,mc,cover,unique⟩ := d.complete k (by rw [← top]; omega)
    unfold Block.covers at cover
    by_cases eq : b.offset = c.offset
    · rw [header h d same mb mc eq]; exact mc
    have lt : c.offset < k := by omega
    obtain ⟨z,mz,zcover,uz⟩ := h.complete c.offset (by omega)
    have next := ih z.offset (by have := zcover.1; omega) z rfl mz
    have cp : 0 < blockBytes c.order := Nat.two_pow_pos _
    obtain ⟨_,_,_,both⟩ := d.complete c.offset (by rw [← top]; omega)
    have hit := (both c mc ⟨Nat.le_refl _,by omega⟩).trans (both z next zcover).symm
    rw [← hit] at mz
    obtain ⟨_,_,_,last⟩ := h.complete k (by omega)
    exact (last b mb ⟨by omega,by omega⟩).trans (last c mz cover).symm ▸ mc

theorem freeFit (h : Heap x n) {order i off : Nat} (hit : (h.freeList order)[i]? = some off) :
    h.start + off + 16 ≤ n ∧ off < noBlock ∧ order < 64 := by
  have member := (h.listed order).2.2 off (List.mem_of_getElem? hit)
  obtain ⟨lo,high,_,fit,_⟩ := h.headers _ member
  have enough : 16 ≤ blockBytes order :=
    Nat.le_trans (show 16 ≤ blockBytes minimumOrder by decide) (Nat.pow_le_pow_right (by decide) lo)
  have max : n < 2^64 := h.sizeWord ▸ StreamDrop.readLE_bound x 0 8
  have := h.maximum
  have := h.containsHeap.2
  unfold noBlock
  dsimp only at fit high
  omega

theorem listEntry (h : Heap x n) (d : Heap y n) (same : Agree n x y) (k i : Nat) :
    (h.freeList k)[i]? = (d.freeList k)[i]? := by
  by_cases ok : k < 64
  case neg =>
    cases e : (h.freeList k)[i]? with
    | some o => exact False.elim (ok (freeFit h e).2.2)
    | none =>
      cases f : (d.freeList k)[i]? with
      | some o => exact False.elim (ok (freeFit d f).2.2)
      | none => rfl
  induction i with
  | zero =>
    have eq := same.read (k := headField k) (w := 8) (Nat.le_trans (head_fits ok) (space h))
    rw [h.heads k ok,d.heads k ok,List.head?_eq_getElem?,List.head?_eq_getElem?] at eq
    cases e : (h.freeList k)[0]? <;> cases f : (d.freeList k)[0]? <;>
      simp only [e,f,link,Option.getD_some,Option.getD_none] at eq
    · rfl
    · have := (freeFit d f).2.1; omega
    · have := (freeFit h e).2.1; omega
    · exact congrArg some eq
  | succ i ih =>
    cases e : (h.freeList k)[i]? with
    | none =>
      have f := ih.symm.trans e
      rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp e; omega),
          List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp f; omega)]
    | some off =>
      have f := ih.symm.trans e
      have fit := (freeFit h e).1
      have eq := same.read (k := h.start+off+8) (w := 8) (by omega)
      rw [(h.links k i off e).1,(heapCoords h d same).1,(d.links k i off f).1] at eq
      cases u : (h.freeList k)[i+1]? <;> cases v : (d.freeList k)[i+1]? <;>
        simp only [u,v,link,Option.getD_some,Option.getD_none] at eq
      · rfl
      · have := (freeFit d v).2.1; omega
      · have := (freeFit h u).2.1; omega
      · exact congrArg some eq

end Quic.OnStopSending
