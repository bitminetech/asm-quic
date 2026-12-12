import Proofs.QuicHeapFreeRISCV64Run

noncomputable section
namespace Quic.HeapFree.RISCV64

open Quic.Baseline Registered
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes Heap Block headField)

def Scoped (p : Buffers) (events : List Event) : Prop :=
  ∀ e ∈ events, permitted p imageBytes.length 0 e

theorem Scoped.append {p : Buffers} {xs ys : List Event} (a : Scoped p xs) (b : Scoped p ys) :
    Scoped p (xs ++ ys) := by
  intro e hit
  exact (List.mem_append.mp hit).elim (a e) (b e)

theorem fetch_width_bounds (pc : Address) (off : Nat) :
    0 < fetchWidth pc off ∧ fetchWidth pc off ≤ 4 := by
  unfold fetchWidth instructionWidth
  split
  · decide
  · split <;> decide

theorem code_fits {p : Buffers} (l : Leases p imageBytes.length 0) {off : Nat} (site : off ∈ sites) :
    inside ⟨p.entry, imageBytes.length⟩ (address p.entry off) (fetchWidth (address p.entry off) off) := by
  have bounds : ∀ off ∈ sites, off+4 ≤ imageBytes.length := by decide +kernel
  have size := fetch_width_bounds (address p.entry off) off
  exact inside_offset (l.valid _ (by simp)) (Nat.le_trans (Nat.add_le_add_left size.2 off) (bounds off site)) size.1

theorem return_outside {a : Invocation} {load : Load .linuxRV}
    (e : LoadedEntry load a) {off : Nat} (site : off ∈ sites) :
    returnPC load ≠ address load.actualEntry off := by
  rintro eq
  obtain ⟨_, _, _, _, ret, _, _, _⟩ := e.linked
  have loc := code_fits e.leases site
  have positive := (fetch_width_bounds (address load.actualEntry off) off).1
  have within : (Region.mk load.actualEntry imageBytes.length).Contains (returnPC load) := by
    rw [eq]
    exact ⟨loc.1, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) loc.2⟩
  exact e.leases.returnOutside (ret.symm ▸ within)

private theorem plain_event {p : Buffers} (l : Leases p imageBytes.length 0) {off : Nat} (site : off ∈ sites) :
    permitted p imageBytes.length 0 (plain p off) := ⟨code_fits l site, by simp [plain]⟩

private theorem offset_event {p : Buffers} (l : Leases p imageBytes.length 0) :
    permitted p imageBytes.length 0 (readEvent p 0 p.offset 8) := by
  refine ⟨code_fits l (off := 0) (by decide), ?_⟩
  intro op hit
  rcases List.mem_singleton.mp hit with rfl
  exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)

private theorem read_at {p : Buffers} (l : Leases p imageBytes.length 0)
    {off d w : Nat} (site : off ∈ sites) (fits : d+w ≤ p.extent) (pos : 0 < w) :
    permitted p imageBytes.length 0 (readEvent p off (ptr p d) w) := by
  refine ⟨code_fits l site, ?_⟩
  intro op hit
  rcases List.mem_singleton.mp hit with rfl
  exact Or.inl (state_fits l fits pos)

private theorem write_at {p : Buffers} (l : Leases p imageBytes.length 0)
    {off d w : Nat} (site : off ∈ sites) (fits : d+w ≤ p.extent) (pos : 0 < w) :
    permitted p imageBytes.length 0 (writeEvent p off (ptr p d) w) := by
  refine ⟨code_fits l site, ?_⟩
  intro op hit
  rcases List.mem_singleton.mp hit with rfl
  exact state_fits l fits pos

theorem offset_scope {p : Buffers} (l : Leases p imageBytes.length 0) : Scoped p (offsetTrace p) := by
  intro e hit
  simp only [offsetTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact offset_event l
  · exact plain_event l (off := 2) (by decide)

theorem return_scope {p : Buffers} (l : Leases p imageBytes.length 0) : Scoped p (returnTrace p) := by
  intro e hit
  simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact plain_event l (off := 190) (by decide)
  · exact plain_event l (off := 192) (by decide)

theorem scan_scope {p : Buffers} (l : Leases p imageBytes.length 0) (n : Nat) : Scoped p (scanTrace p n) := by
  induction n with
  | zero =>
    intro e hit
    simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact plain_event l (off := 24) (by decide)
    · exact plain_event l (off := 28) (by decide)
  | succ n ih =>
    apply Scoped.append _ ih
    intro e hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · exact plain_event l (off := 24) (by decide)
    · exact plain_event l (off := 28) (by decide)
    · exact plain_event l (off := 32) (by decide)
    · exact plain_event l (off := 34) (by decide)
    · exact plain_event l (off := 36) (by decide)

theorem entry_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    (l : Leases p imageBytes.length 0) {b : Block} (member : b ∈ heap.blocks) :
    Scoped p (entryTrace p heap.start b.offset heap.top) := by
  have f := (block_bounds heap member).2
  have lo := heap.containsHeap.1
  have hi := heap.containsHeap.2
  unfold Quic.HeapAlloc.fixedBytes at lo
  have geometry : Scoped p (geometryTrace p) := by
    intro e hit
    simp only [geometryTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain_event l (off := 4) (by decide)
    · exact read_at l (off := 6) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 10) (by decide)
    · exact plain_event l (off := 14) (by decide)
    · exact plain_event l (off := 16) (by decide)
    · exact read_at l (off := 18) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 22) (by decide)
  have debit : Scoped p (usedTrace p (heap.start+b.offset)) := by
    intro e hit
    simp only [usedTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain_event l (off := 38) (by decide)
    · exact plain_event l (off := 42) (by decide)
    · exact read_at l (off := 46) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 50) (by decide)
    · exact plain_event l (off := 52) (by decide)
    · exact read_at l (off := 56) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 60) (by decide)
    · exact write_at l (off := 64) (by decide) (by omega) (by decide)
  exact ((offset_scope l).append geometry).append ((scan_scope l _).append debit)

theorem stop_scope {p : Buffers} (l : Leases p imageBytes.length 0) : Scoped p (stopProbe p) := by
  intro e hit
  simp only [stopProbe, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl
  exact plain_event l (off := 68) (by decide)

theorem basic_scope {p : Buffers} {start buddy : Nat} (l : Leases p imageBytes.length 0)
    (fits : start+buddy+24 ≤ p.extent) : Scoped p (basicProbe p start buddy) := by
  intro e hit
  simp only [basicProbe, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_event l (off := 72) (by decide)
  · exact plain_event l (off := 74) (by decide)
  · exact plain_event l (off := 78) (by decide)
  · exact plain_event l (off := 80) (by decide)
  · exact read_at l (off := 84) (by decide) (by omega) (by decide)
  · exact plain_event l (off := 88) (by decide)

theorem order_scope {p : Buffers} {start buddy : Nat} (l : Leases p imageBytes.length 0)
    (fits : start+buddy+24 ≤ p.extent) : Scoped p (orderProbe p start buddy) := by
  intro e hit
  simp only [orderProbe, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact read_at l (off := 90) (by decide) (by omega) (by decide)
  · exact plain_event l (off := 94) (by decide)

theorem merge_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent} {order offset : Nat}
    (l : Leases p imageBytes.length 0) (member : ⟨buddyOffset offset order, order, true⟩ ∈ heap.blocks) :
    Scoped p (mergeTrace p heap.start offset order (neighbors (heap.freeList order) (buddyOffset offset order))) := by
  let buddy := buddyOffset offset order
  let pair := neighbors (heap.freeList order) buddy
  have f : heap.start + buddy + 24 ≤ p.extent := (block_bounds heap member).2
  have ord : order ≤ heap.top := (heap.headers _ member).2.1
  have hf := Quic.HeapAlloc.head_fits (Nat.lt_of_le_of_lt ord heap.maximum)
  have lo := heap.containsHeap.1
  have hi := heap.containsHeap.2
  have headFit : headField order+8 ≤ p.extent := by omega
  have links : Scoped p (linkTrace p (heap.start+buddy)) := by
    intro e hit
    simp only [linkTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact read_at l (off := 98) (by decide) (by omega) (by decide)
    · exact read_at l (off := 102) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 106) (by decide)
  have prev : Scoped p (prevTrace p heap.start order pair.1) := by
    cases h : pair.1 with
    | none =>
      intro e hit
      simp only [prevTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl
      · exact plain_event l (off := 108) (by decide)
      · exact plain_event l (off := 120) (by decide)
      · exact plain_event l (off := 124) (by decide)
      · exact write_at l (off := 126) (by decide) headFit (by decide)
    | some n =>
      have bound : heap.start+n+24 ≤ p.extent :=
        (block_bounds heap ((heap.listed order).2.2 n (neighbors_prev h))).2
      intro e hit
      simp only [prevTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl
      · exact plain_event l (off := 108) (by decide)
      · exact plain_event l (off := 112) (by decide)
      · exact write_at l (off := 116) (by decide) (by omega) (by decide)
      · exact plain_event l (off := 118) (by decide)
  have next : Scoped p (nextTrace p heap.start pair.2) := by
    cases h : pair.2 with
    | none =>
      intro e hit
      simp only [nextTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl
      exact plain_event l (off := 128) (by decide)
    | some n =>
      have bound : heap.start+n+24 ≤ p.extent :=
        (block_bounds heap ((heap.listed order).2.2 n (neighbors_next h))).2
      intro e hit
      simp only [nextTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact plain_event l (off := 128) (by decide)
      · exact plain_event l (off := 132) (by decide)
      · exact write_at l (off := 136) (by decide) (by omega) (by decide)
  have tail : Scoped p (mergeTail p (heap.start+buddy) offset buddy) := by
    unfold mergeTail
    split
    ·
      intro e hit
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl
      · exact write_at l (off := 138) (by decide) (by omega) (by decide)
      · exact plain_event l (off := 142) (by decide)
      · exact plain_event l (off := 148) (by decide)
      · exact plain_event l (off := 150) (by decide)
    ·
      intro e hit
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl
      · exact write_at l (off := 138) (by decide) (by omega) (by decide)
      · exact plain_event l (off := 142) (by decide)
      · exact plain_event l (off := 146) (by decide)
      · exact plain_event l (off := 148) (by decide)
      · exact plain_event l (off := 150) (by decide)
  exact ((links.append prev).append next).append tail

theorem loop_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    {anchor : Block} (l : Leases p imageBytes.length 0) (fuel : Nat)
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
    have basic := (stop_scope l).append (basic_scope l fits)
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
    (loopTrace p start blocks lists fuel offset order).length ≤ 28 * fuel + 1 := by
  induction fuel generalizing offset order with
  | zero => simp [loopTrace, stopProbe]
  | succ fuel ih =>
    simp only [loopTrace]
    split
    · split
      · have smaller := ih (min offset (buddyOffset offset order)) (order+1)
        cases hp : (neighbors (lists order) (buddyOffset offset order)).1 <;>
          cases hn : (neighbors (lists order) (buddyOffset offset order)).2 <;>
          by_cases le : offset ≤ buddyOffset offset order <;>
          simp [mergeTrace, mergeTail, basicProbe, stopProbe, orderProbe, linkTrace, prevTrace, nextTrace, hp, hn, le] <;>
          first | omega | (rw [Nat.min_eq_left le] at smaller; omega)
      · simp [basicProbe, stopProbe, orderProbe]; omega
    · simp [basicProbe, stopProbe]; omega

theorem push_scope {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    (l : Leases p imageBytes.length 0) {offset order : Nat}
    (fit : heap.start + offset + 24 ≤ p.extent) (ord : order ≤ heap.top) :
    Scoped p (pushTrace p heap.start offset order (heap.freeList order).head?) := by
  have hf := Quic.HeapAlloc.head_fits (Nat.lt_of_le_of_lt ord heap.maximum)
  have lo := heap.containsHeap.1
  have hi := heap.containsHeap.2
  have headFit : headField order+8 ≤ p.extent := by omega
  have headers : Scoped p (pushHeaders p (heap.start+offset)) := by
    intro e hit
    simp only [pushHeaders, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain_event l (off := 152) (by decide)
    · exact write_at l (off := 156) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 160) (by decide)
    · exact write_at l (off := 162) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 164) (by decide)
    · exact plain_event l (off := 168) (by decide)
  have links : Scoped p (pushLinks p (heap.start+offset) order) := by
    intro e hit
    simp only [pushLinks, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact read_at l (off := 170) (by decide) headFit (by decide)
    · exact write_at l (off := 172) (by decide) (by omega) (by decide)
    · exact plain_event l (off := 174) (by decide)
    · exact write_at l (off := 176) (by decide) (by omega) (by decide)
  have old : Scoped p ((heap.freeList order).head?.toList.flatMap fun n =>
      [plain p 182, writeEvent p 186 (ptr p (heap.start+n+16)) 8]) := by
    cases head : (heap.freeList order).head? with
    | none => intro e hit; cases hit
    | some n =>
      have bound : heap.start+n+24 ≤ p.extent :=
        (block_bounds heap ((heap.listed order).2.2 n (List.mem_of_head? head))).2
      intro e hit
      simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact plain_event l (off := 182) (by decide)
      · exact write_at l (off := 186) (by decide) (by omega) (by decide)
  have test : Scoped p [plain p 178] := by
    intro e hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl
    exact plain_event l (off := 178) (by decide)
  have publish : Scoped p [writeEvent p 188 (ptr p (headField order)) 8] := by
    intro e hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl
    exact write_at l (off := 188) (by decide) headFit (by decide)
  exact (headers.append links).append (((test.append old).append publish).append (return_scope l))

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
    (l : Leases p imageBytes.length 0) {b : Block} (bm : b ∈ heap.blocks) (used : b.free = false) :
    Scoped p (releaseTrace p heap b) := by
  have seed := history_start bm used
  have done := history_done (heap.top-b.order) seed rfl
  exact ((entry_scope l bm).append (loop_scope l _ seed rfl)).append
    (push_scope l (header_bounds done).1 done.aligned.orderBound)

theorem scan_length (p : Buffers) (n : Nat) : (scanTrace p n).length = 5*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scanTrace, ih]; omega

theorem release_length (p : Buffers) {m : Bytes} {extent : Nat}
    (heap : Heap m extent) (b : Block) : (releaseTrace p heap b).length ≤ 2400 := by
  have steps := loop_length p heap.start heap.blocks heap.freeList (heap.top-b.order) b.offset b.order
  have max := heap.maximum
  let r := coalesce heap (heap.top-b.order) b.offset b.order
  have tail : (pushTrace p heap.start r.offset r.order (heap.freeList r.order).head?).length ≤ 16 := by
    cases (heap.freeList r.order).head? <;>
      simp [pushTrace, pushHeaders, pushLinks, pushTail, returnTrace]
  have entry : (entryTrace p heap.start b.offset heap.top).length = 19+5*heap.top := by
    simp [entryTrace, offsetTrace, geometryTrace, usedTrace, scan_length]
    omega
  change (entryTrace p heap.start b.offset heap.top ++ loopTrace p heap.start heap.blocks heap.freeList
    (heap.top-b.order) b.offset b.order ++ pushTrace p heap.start r.offset r.order
      (heap.freeList r.order).head?).length ≤ _
  simp only [List.length_append, entry]
  omega

end Quic.HeapFree.RISCV64
