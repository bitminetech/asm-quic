import Proofs.QuicHeapFreeARM64Run

namespace Quic.HeapFree.ARM64

open Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block headField)

def Scoped (p : Buffers) (events : List Event) : Prop :=
  ∀ e ∈ events, permitted p image.length 0 e

theorem Scoped.append {p : Buffers} {xs ys : List Event} (a : Scoped p xs) (b : Scoped p ys) :
    Scoped p (xs ++ ys) := by
  intro e hit
  exact (List.mem_append.mp hit).elim (a e) (b e)

private theorem read_at {p : Buffers} (l : Leases p image.length 0)
    (i : Fin words.length) {d w : Nat} (fits : d+w ≤ p.extent) (pos : 0 < w) :
    permitted p image.length 0 ⟨pcAt p.entry i.val, 4, [(.read, ptr p d, w)]⟩ :=
  read_event l i (Or.inl (state_fits l fits pos))

private theorem write_at {p : Buffers} (l : Leases p image.length 0)
    (i : Fin words.length) {d w : Nat} (fits : d+w ≤ p.extent) (pos : 0 < w) :
    permitted p image.length 0 (writeEvent p i.val d w) :=
  write_event l i (state_fits l fits pos)

theorem entry_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    (l : Leases p image.length 0) {b : Block} (member : b ∈ heap.blocks) :
    Scoped p (entryTrace p heap.start b.offset) := by
  have f := (block_bounds heap member).2
  have lo := heap.containsHeap.1
  have hi := heap.containsHeap.2
  unfold Quic.HeapAlloc.fixedBytes at lo
  intro e hit
  simp only [entryTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact read_event l ⟨0, by decide⟩ (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  · exact plain_event l ⟨1, by decide⟩
  · exact read_at l ⟨2, by decide⟩ (by omega) (by decide)
  · exact plain_event l ⟨3, by decide⟩
  · exact plain_event l ⟨4, by decide⟩
  · exact plain_event l ⟨5, by decide⟩
  · exact read_at l ⟨6, by decide⟩ (by omega) (by decide)
  · exact plain_event l ⟨7, by decide⟩
  · exact plain_event l ⟨8, by decide⟩
  · exact plain_event l ⟨9, by decide⟩
  · exact plain_event l ⟨10, by decide⟩
  · exact read_at l ⟨11, by decide⟩ (by omega) (by decide)
  · exact plain_event l ⟨12, by decide⟩
  · exact plain_event l ⟨13, by decide⟩
  · exact read_at l ⟨14, by decide⟩ (by omega) (by decide)
  · exact plain_event l ⟨15, by decide⟩
  · exact write_at l ⟨16, by decide⟩ (by omega) (by decide)

theorem stop_scope {p : Buffers} (l : Leases p image.length 0) : Scoped p (stopProbe p) := by
  intro e hit
  simp only [stopProbe, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact plain_event l ⟨17, by decide⟩
  · exact plain_event l ⟨18, by decide⟩

theorem basic_scope {p : Buffers} {start buddy : Nat}
    (l : Leases p image.length 0) (fits : start+buddy+24 ≤ p.extent) :
    Scoped p (basicProbe p start buddy) := by
  apply (stop_scope l).append
  intro e hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_event l ⟨19, by decide⟩
  · exact plain_event l ⟨20, by decide⟩
  · exact plain_event l ⟨21, by decide⟩
  · exact plain_event l ⟨22, by decide⟩
  · exact read_at l ⟨23, by decide⟩ (by omega) (by decide)
  · exact plain_event l ⟨24, by decide⟩

theorem order_scope {p : Buffers} {start buddy : Nat}
    (l : Leases p image.length 0) (fits : start+buddy+24 ≤ p.extent) :
    Scoped p (orderProbe p start buddy) := by
  intro e hit
  simp only [orderProbe, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact read_at l ⟨25, by decide⟩ (by omega) (by decide)
  · exact plain_event l ⟨26, by decide⟩
  · exact plain_event l ⟨27, by decide⟩

theorem merge_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent} {order buddy : Nat}
    (l : Leases p image.length 0) (member : ⟨buddy, order, true⟩ ∈ heap.blocks) :
    Scoped p (mergeEvents p heap.start order buddy (neighbors (heap.freeList order) buddy)) := by
  have f : heap.start + buddy + 24 ≤ p.extent := (block_bounds heap member).2
  have ord : order ≤ heap.top := (heap.headers _ member).2.1
  have hf := Quic.HeapAlloc.head_fits (Nat.lt_of_le_of_lt ord heap.maximum)
  have lo := heap.containsHeap.1
  have hi := heap.containsHeap.2
  unfold Quic.HeapAlloc.fixedBytes at lo hf
  have headFit : headField order+8 ≤ p.extent := by omega
  have prev : Scoped p (prevTrace p heap.start order (neighbors (heap.freeList order) buddy).1) := by
    cases h : (neighbors (heap.freeList order) buddy).1 with
    | none =>
      intro e hit
      simp only [prevTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact plain_event l ⟨30, by decide⟩
      · exact plain_event l ⟨31, by decide⟩
      · exact write_at l ⟨35, by decide⟩ headFit (by decide)
    | some n =>
      have bound : heap.start+n+24 ≤ p.extent :=
        (block_bounds heap ((heap.listed order).2.2 n (neighbors_prev h))).2
      intro e hit
      simp only [prevTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl
      · exact plain_event l ⟨30, by decide⟩
      · exact plain_event l ⟨31, by decide⟩
      · exact plain_event l ⟨32, by decide⟩
      · exact write_at l ⟨33, by decide⟩ (by omega) (by decide)
      · exact plain_event l ⟨34, by decide⟩
  have next : Scoped p (nextTrace p heap.start (neighbors (heap.freeList order) buddy).2) := by
    cases h : (neighbors (heap.freeList order) buddy).2 with
    | none =>
      intro e hit
      simp only [nextTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact plain_event l ⟨36, by decide⟩
      · exact plain_event l ⟨37, by decide⟩
    | some n =>
      have bound : heap.start+n+24 ≤ p.extent :=
        (block_bounds heap ((heap.listed order).2.2 n (neighbors_next h))).2
      intro e hit
      simp only [nextTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl
      · exact plain_event l ⟨36, by decide⟩
      · exact plain_event l ⟨37, by decide⟩
      · exact plain_event l ⟨38, by decide⟩
      · exact write_at l ⟨39, by decide⟩ (by omega) (by decide)
  have links : Scoped p (linkReads p heap.start buddy) := by
    intro e hit
    simp only [linkReads, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact read_at l ⟨28, by decide⟩ (by omega) (by decide)
    · exact read_at l ⟨29, by decide⟩ (by omega) (by decide)
  apply ((links.append prev).append next).append
  intro e hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl
  · exact write_at l ⟨40, by decide⟩ (by omega) (by decide)
  · exact plain_event l ⟨41, by decide⟩
  · exact plain_event l ⟨42, by decide⟩
  · exact plain_event l ⟨43, by decide⟩
  · exact plain_event l ⟨44, by decide⟩

theorem loop_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {anchor : Block} (l : Leases p image.length 0) (fuel : Nat)
    {offset order : Nat} {history : List Merge} (h : History heap anchor offset order history)
    (bound : fuel = heap.top-order) :
    Scoped p (loopTrace p heap.start heap.blocks heap.freeList fuel offset order) := by
  induction fuel generalizing offset order history with
  | zero => exact stop_scope l
  | succ fuel ih =>
    have below : order < heap.top := by omega
    obtain ⟨b, bm, atB, _⟩ := buddy_is_header heap h.anchorMember h.aligned below h.orderLower h.coversAnchor
    have fits : heap.start + buddyOffset offset order + 24 ≤ p.extent := by
      rw [← atB]
      exact (block_bounds heap bm).2
    have basic := basic_scope l fits
    have orderCheck := order_scope l fits
    simp only [loopTrace]
    split
    · apply basic.append (orderCheck.append ?_)
      split
      · rename_i found
        have member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks := by
          simpa [List.contains_eq_mem] using found
        exact (merge_scope l member).append (ih (history_merge h below member) (by omega))
      · intro e hit
        cases hit
    · exact basic

theorem loop_length (p : Buffers) (start : Nat) (blocks : List Block) (lists : Nat → List Nat)
    (fuel offset order : Nat) :
    (loopTrace p start blocks lists fuel offset order).length ≤ 28 * fuel + 2 := by
  induction fuel generalizing offset order with
  | zero => simp [loopTrace, stopProbe]
  | succ fuel ih =>
    simp only [loopTrace]
    split
    · rename_i free
      split
      · have smaller := ih (min offset (buddyOffset offset order)) (order+1)
        cases hp : (neighbors (lists order) (buddyOffset offset order)).1 <;>
          cases hn : (neighbors (lists order) (buddyOffset offset order)).2 <;>
          simp only [mergeEvents, basicProbe, stopProbe, orderProbe, linkReads, prevTrace, nextTrace,
            List.length_append, List.length_cons, List.length_nil, hp, hn] <;> omega
      · simp [basicProbe, stopProbe, orderProbe]; omega
    · simp [basicProbe, stopProbe]; omega

theorem push_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    (l : Leases p image.length 0) {offset order : Nat}
    (fit : heap.start + offset + 24 ≤ p.extent) (ord : order ≤ heap.top) :
    Scoped p (pushTrace p heap.start offset order (heap.freeList order).head?) := by
  have hf := Quic.HeapAlloc.head_fits (Nat.lt_of_le_of_lt ord heap.maximum)
  have lo := heap.containsHeap.1
  have hi := heap.containsHeap.2
  have headFit : headField order+8 ≤ p.extent := by omega
  have headers : Scoped p (headerTrace p (heap.start+offset)) := by
    intro e hit
    simp only [headerTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact plain_event l ⟨45, by decide⟩
    · exact write_at l ⟨46, by decide⟩ (by omega) (by decide)
    · exact plain_event l ⟨47, by decide⟩
    · exact write_at l ⟨48, by decide⟩ (by omega) (by decide)
  have links : Scoped p (pushLinkTrace p (heap.start+offset) order) := by
    intro e hit
    simp only [pushLinkTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact read_at l ⟨49, by decide⟩ headFit (by decide)
    · exact write_at l ⟨50, by decide⟩ (by omega) (by decide)
    · exact plain_event l ⟨51, by decide⟩
    · exact write_at l ⟨52, by decide⟩ (by omega) (by decide)
  have test : Scoped p [plain p 53, plain p 54] := by
    intro e hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact plain_event l ⟨53, by decide⟩
    · exact plain_event l ⟨54, by decide⟩
  have old : Scoped p ((heap.freeList order).head?.toList.flatMap fun n =>
      [plain p 55, writeEvent p 56 (heap.start+n+16) 8]) := by
    cases head : (heap.freeList order).head? with
    | none =>
      intro e hit
      cases hit
    | some n =>
      have f : heap.start+n+24 ≤ p.extent :=
        (block_bounds heap ((heap.listed order).2.2 n (List.mem_of_head? head))).2
      intro e hit
      simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact plain_event l ⟨55, by decide⟩
      · exact write_at l ⟨56, by decide⟩ (by omega) (by decide)
  have finish : Scoped p [writeEvent p 57 (headField order) 8, plain p 58, plain p 59] := by
    intro e hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact write_at l ⟨57, by decide⟩ headFit (by decide)
    · exact plain_event l ⟨58, by decide⟩
    · exact plain_event l ⟨59, by decide⟩
  exact (headers.append links).append ((test.append old).append finish)

theorem history_done {m : Bytes} {extent : Nat} {heap : Heap m extent}
    {anchor : Block} (fuel : Nat) {offset order : Nat} {history : List Merge}
    (h : History heap anchor offset order history) (bound : fuel = heap.top-order) :
    let r := coalesce heap fuel offset order
    History heap anchor r.offset r.order (history ++ r.merges) := by
  induction fuel generalizing offset order history with
  | zero => simpa [coalesce] using h
  | succ fuel ih =>
    simp only [coalesce]
    split
    · rename_i found
      have member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks := by
        simpa [List.contains_eq_mem] using found
      have next := history_merge h (by omega) member
      simpa [List.append_assoc] using ih next (by omega)
    · simpa using h

theorem release_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    (l : Leases p image.length 0) {b : Block} (bm : b ∈ heap.blocks) (used : b.free = false) :
    Scoped p (releaseTrace p heap b) := by
  have seed := history_start bm used
  have done := history_done (heap.top-b.order) seed rfl
  exact ((entry_scope l bm).append (loop_scope l _ seed rfl)).append
    (push_scope l (header_bounds done).1 done.aligned.orderBound)

theorem release_length (p : Buffers) {m : Bytes} {extent : Nat}
    (heap : Heap m extent) (b : Block) : (releaseTrace p heap b).length ≤ 2400 := by
  have steps := loop_length p heap.start heap.blocks heap.freeList (heap.top-b.order) b.offset b.order
  have max := heap.maximum
  let r := coalesce heap (heap.top-b.order) b.offset b.order
  have tail : (pushTrace p heap.start r.offset r.order (heap.freeList r.order).head?).length ≤ 15 := by
    cases (heap.freeList r.order).head? <;>
      simp [pushTrace, headerTrace, pushLinkTrace, pushTailTrace]
  have entry : (entryTrace p heap.start b.offset).length = 17 := rfl
  change ((entryTrace p heap.start b.offset ++ loopTrace p heap.start heap.blocks heap.freeList
    (heap.top-b.order) b.offset b.order) ++
    pushTrace p heap.start r.offset r.order (heap.freeList r.order).head?).length ≤ _
  simp only [List.length_append, entry]
  omega

end Quic.HeapFree.ARM64
