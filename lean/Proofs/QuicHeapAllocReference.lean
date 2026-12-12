import Expected.QuicHeapAllocContract

namespace Quic.HeapAlloc

open Registered Quic.Baseline

theorem mem_orders {order : Nat} : order ∈ orders ↔ minimumOrder ≤ order ∧ order < 64 := by
  simp only [orders, List.mem_map, List.mem_range, minimumOrder]
  constructor
  · rintro ⟨i, bound, rfl⟩
    omega
  · intro bound
    exact ⟨order - 6, by omega, by omega⟩

theorem block_le_block {a b : Nat} : blockBytes a ≤ blockBytes b ↔ a ≤ b :=
  Nat.pow_le_pow_iff_right (by decide)

theorem block_lt_block {a b : Nat} : blockBytes a < blockBytes b ↔ a < b :=
  Nat.pow_lt_pow_iff_right (by decide)

theorem block_double (a : Nat) : blockBytes (a + 1) = blockBytes a * 2 := by
  simp [blockBytes, Nat.pow_succ]

theorem block_min {order : Nat} (h : minimumOrder ≤ order) : 64 ≤ blockBytes order :=
  block_le_block.mpr h

theorem block_max {order : Nat} (h : order < 64) : blockBytes order ≤ 2 ^ 63 :=
  block_le_block.mpr (by omega)

theorem block_aligned {order : Nat} (h : minimumOrder ≤ order) : blockBytes order % 8 = 0 := by
  have eq : order = 3 + (order - 3) := by unfold minimumOrder at h; omega
  unfold blockBytes
  rw [eq, Nat.pow_add]
  simp

theorem head_fits {order : Nat} (h : order < 64) : headField order + 8 ≤ fixedBytes := by
  unfold headField fixedBytes
  omega

theorem head_aligned (order : Nat) : headField order % 8 = 0 := by
  unfold headField
  omega

private theorem find_order (p : Nat → Bool) {xs : List Nat} (ordered : xs.Pairwise (· < ·))
    {k : Nat} (mem : k ∈ xs) (hit : p k) (earlier : ∀ j ∈ xs, j < k → ¬ p j) :
    xs.find? p = some k := by
  induction xs with
  | nil => simp at mem
  | cons j tail ih =>
    rcases List.mem_cons.mp mem with rfl | tailMem
    · exact List.find?_cons_of_pos hit
    · obtain ⟨orderedHead, orderedTail⟩ := List.pairwise_cons.mp ordered
      rw [List.find?_cons_of_neg (earlier j (by simp) (orderedHead k tailMem))]
      exact ih orderedTail tailMem (fun x hx => earlier x (List.mem_cons_of_mem j hx))

private theorem earlier_of_find (p : Nat → Bool) {xs : List Nat} (ordered : xs.Pairwise (· < ·))
    {k : Nat} (hit : xs.find? p = some k) (j : Nat) (mem : j ∈ xs) (lt : j < k) :
    ¬ p j := by
  induction xs with
  | nil => simp at mem
  | cons hd tail ih =>
    rcases List.find?_cons_eq_some.mp hit with ⟨yes, rfl⟩ | ⟨no, rest⟩
    · rcases List.mem_cons.mp mem with rfl | inTail
      · omega
      · have after := (List.pairwise_cons.mp ordered).1 j inTail
        omega
    · rcases List.mem_cons.mp mem with rfl | inTail
      · simpa using no
      · exact ih (List.pairwise_cons.mp ordered).2 rest inTail

theorem ordered_orders : orders.Pairwise (· < ·) := by decide +kernel

theorem request_some {n k : Nat} (h : requestedOrder n = some k) :
    minimumOrder ≤ k ∧ k < 64 ∧ n + headerBytes ≤ blockBytes k ∧
      ∀ j, minimumOrder ≤ j → j < k → blockBytes j < n + headerBytes := by
  obtain ⟨lo, hi⟩ := mem_orders.mp (List.mem_of_find?_eq_some h)
  have fits := List.find?_some (p := fun j => decide (n + headerBytes ≤ blockBytes j)) h
  refine ⟨lo, hi, of_decide_eq_true fits, ?_⟩
  intro j start lt
  have skip := earlier_of_find _ ordered_orders h j (mem_orders.mpr ⟨start, by omega⟩) lt
  simpa only [decide_eq_true_eq, Nat.not_le] using skip

theorem requestedOrder_eq {n k : Nat} (lo : minimumOrder ≤ k) (hi : k < 64)
    (fits : n + headerBytes ≤ blockBytes k)
    (smaller : ∀ j, minimumOrder ≤ j → j < k → blockBytes j < n + headerBytes) :
    requestedOrder n = some k := by
  apply find_order _ ordered_orders (mem_orders.mpr ⟨lo, hi⟩) (decide_eq_true fits)
  intro j hj lt
  simpa using smaller j (mem_orders.mp hj).1 lt

theorem requestedOrder_oversize {n top : Nat} (large : blockBytes top < n + headerBytes)
    (mem : Bytes) : select mem (blockBytes top) n = none := by
  unfold select
  cases h : requestedOrder n with
  | none => rfl
  | some want =>
    have fits := (request_some h).2.2.1
    have infeasible : orders.find? (fun order =>
        decide (want ≤ order ∧ blockBytes order ≤ blockBytes top ∧
          readLE mem (headField order) 8 ≠ noBlock)) = none := by
      apply List.find?_eq_none.mpr
      intro order member
      simp only [decide_eq_true_eq]
      intro ⟨low, high, _⟩
      have mono := block_le_block.mpr low
      omega
    change ((orders.find? fun order => decide (want ≤ order ∧
      blockBytes order ≤ blockBytes top ∧ readLE mem (headField order) 8 ≠ noBlock)).bind
      fun order => some (want, order, readLE mem (headField order) 8)) = none
    rw [infeasible]
    rfl

theorem selection_eq {mem : Bytes} {n top want k : Nat}
    (request : requestedOrder n = some want) (lo : want ≤ k) (hi : k ≤ top)
    (topBound : top < 64) (present : readLE mem (headField k) 8 ≠ noBlock)
    (empty : ∀ j, want ≤ j → j < k → readLE mem (headField j) 8 = noBlock) :
    select mem (blockBytes top) n = some (want, k, readLE mem (headField k) 8) := by
  have wantMin := (request_some request).1
  have found : orders.find? (fun order =>
      decide (want ≤ order ∧ blockBytes order ≤ blockBytes top ∧
        readLE mem (headField order) 8 ≠ noBlock)) = some k := by
    apply find_order _ ordered_orders (mem_orders.mpr ⟨by omega, by omega⟩)
    · exact decide_eq_true ⟨lo, block_le_block.mpr hi, present⟩
    · intro j hj hlt
      simp only [decide_eq_true_eq]
      intro ⟨wantLe, _, existsBlock⟩
      exact existsBlock (empty j wantLe hlt)
  rw [select, request]
  change ((orders.find? fun order => decide (want ≤ order ∧
    blockBytes order ≤ blockBytes top ∧ readLE mem (headField order) 8 ≠ noBlock)).bind
    fun order => some (want, order, readLE mem (headField order) 8)) = some (want, k, readLE mem (headField k) 8)
  rw [found]
  rfl

theorem selection_exhausted {mem : Bytes} {n top want : Nat}
    (request : requestedOrder n = some want)
    (empty : ∀ j, want ≤ j → j ≤ top → readLE mem (headField j) 8 = noBlock) :
    select mem (blockBytes top) n = none := by
  have absent : orders.find? (fun order =>
      decide (want ≤ order ∧ blockBytes order ≤ blockBytes top ∧
        readLE mem (headField order) 8 ≠ noBlock)) = none := by
    apply List.find?_eq_none.mpr
    intro order member
    simp only [decide_eq_true_eq]
    intro ⟨lo, hi, other⟩
    exact other (empty order lo (block_le_block.mp hi))
  rw [select, request]
  change ((orders.find? fun order => decide (want ≤ order ∧
    blockBytes order ≤ blockBytes top ∧ readLE mem (headField order) 8 ≠ noBlock)).bind
    fun order => some (want, order, readLE mem (headField order) 8)) = none
  rw [absent]
  rfl

theorem selected_free {mem : Bytes} {extent : Nat} (heap : Heap mem extent) {k : Nat}
    (bound : k < 64) (present : readLE mem (headField k) 8 ≠ noBlock) :
    let offset := readLE mem (headField k) 8
    ⟨offset, k, true⟩ ∈ heap.blocks ∧
      (heap.freeList k).head? = some offset := by
  dsimp
  have heads := heap.heads k bound
  cases eq : (heap.freeList k).head? with
  | none => exact False.elim (present (by simpa [eq, link] using heads))
  | some offset =>
    have same : readLE mem (headField k) 8 = offset := by simpa [eq, link] using heads
    exact ⟨same ▸ (heap.listed k).2.2 offset (List.mem_of_head? eq), congrArg some same.symm⟩

theorem next_free {mem : Bytes} {extent : Nat} (heap : Heap mem extent) {k offset : Nat}
    (head : (heap.freeList k).head? = some offset)
    (present : readLE mem (heap.start + offset + 8) 8 ≠ noBlock) :
    let next := readLE mem (heap.start + offset + 8) 8
    ⟨next, k, true⟩ ∈ heap.blocks ∧ next ≠ offset := by
  dsimp
  rw [List.head?_eq_getElem?] at head
  have read := (heap.links k 0 offset head).1
  cases eq : (heap.freeList k)[1]? with
  | none => exact False.elim (present (by simpa [eq, link] using read))
  | some next =>
    have same : readLE mem (heap.start + offset + 8) 8 = next := by
      simpa [eq, link] using read
    rw [same]
    have hn := List.mem_of_getElem? eq
    refine ⟨(heap.listed k).2.2 next hn, ?_⟩
    intro equal
    have pair := (heap.listed k).1
    obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp (List.head?_eq_getElem?.trans head)
    rw [htail, List.nodup_cons] at pair
    apply pair.1
    apply List.mem_of_head?
    rw [List.head?_eq_getElem?]
    simpa [htail, equal] using eq

theorem offset_free_bounds {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {offset k : Nat} (member : ⟨offset, k, true⟩ ∈ heap.blocks) :
    offset % 8 = 0 ∧ heap.start + offset + 24 ≤ extent := by
  have facts := heap.headers _ member
  dsimp only at facts
  obtain ⟨lo, _, alignment, bound, _, _⟩ := facts
  have size := block_min lo
  refine ⟨?_, by have fit := heap.containsHeap.2; omega⟩
  have mult := block_aligned lo
  rw [← Nat.mod_mod_of_dvd offset (Nat.dvd_of_mod_eq_zero mult), alignment]

theorem split_fits {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {offset k j : Nat} (member : ⟨offset, k, true⟩ ∈ heap.blocks)
    (minimum : minimumOrder ≤ j) (below : j < k) :
    (heap.start + offset + blockBytes j) % 8 = 0 ∧
      heap.start + offset + blockBytes j + 24 ≤ extent := by
  obtain ⟨alignment, _⟩ := offset_free_bounds heap member
  have start := heap.startAligned
  have part := block_aligned minimum
  refine ⟨by simp only [Nat.add_mod _ _ 8, alignment, start, part, Nat.zero_add, Nat.zero_mod], ?_⟩
  have whole := block_le_block.mpr (show j + 1 ≤ k by omega)
  rw [block_double] at whole
  have lower := block_min minimum
  have fit := heap.containsHeap.2
  have ends := (heap.headers _ member).2.2.2.1
  dsimp at ends
  omega

theorem selection_bounds {mem : Bytes} {n top want k offset : Nat}
    (found : select mem (blockBytes top) n = some (want, k, offset)) :
    requestedOrder n = some want ∧ want ≤ k ∧ k ≤ top ∧ k < 64 ∧
    offset = readLE mem (headField k) 8 ∧ offset ≠ noBlock := by
  unfold select at found
  cases w : requestedOrder n with
  | none => simp [w] at found
  | some min =>
    rw [w] at found
    let pred := fun order => decide (min ≤ order ∧ blockBytes order ≤ blockBytes top ∧
      readLE mem (headField order) 8 ≠ noBlock)
    change ((orders.find? pred).bind
      fun order => some (min, order, readLE mem (headField order) 8)) = _ at found
    cases h : orders.find? pred with
    | none => simp [h] at found
    | some hit =>
      have hspec := of_decide_eq_true (List.find?_some (p := pred) h)
      obtain ⟨lo, hi, ok⟩ := hspec
      have bound := (mem_orders.mp (List.mem_of_find?_eq_some h)).2
      simp only [h, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact ⟨rfl, lo, block_le_block.mp hi, bound, rfl, ok⟩

theorem success_fits {mem : Bytes} {extent n want k offset : Nat}
    (heap : Heap mem extent)
    (ok : select mem (blockBytes heap.top) n = some (want, k, offset)) :
    0 < (result mem n).payload ∧ (result mem n).payload + n ≤ extent := by
  obtain ⟨req, lo, _, kBound, eq, present⟩ := selection_bounds ok
  subst offset
  have member := (selected_free heap kBound present).1
  have whole := (heap.headers _ member).2.2.2.1
  dsimp at whole
  have need := (request_some req).2.2.1
  have enough := block_le_block.mpr lo
  have ⟨start, endFits⟩ := heap.containsHeap
  unfold result
  rw [heap.size, ok, heap.startWord]
  simp only
  unfold fixedBytes at start
  unfold headerBytes at need ⊢
  omega

theorem zero_means_no_writes {mem : Bytes} {extent n : Nat}
    (heap : Heap mem extent) (none : (result mem n).payload = 0) :
    (result mem n).writes = [] := by
  cases ok : select mem (blockBytes heap.top) n with
  | none => simp [result, heap.size, ok]
  | some hit =>
    obtain ⟨want, order, offset⟩ := hit
    have positive := (success_fits heap ok).1
    omega

set_option maxHeartbeats 1200000 in
theorem result_writes_fit {mem : Bytes} {extent n : Nat} (heap : Heap mem extent) :
    ∀ w ∈ (result mem n).writes, w.offset + w.width ≤ extent := by
  intro w written
  cases ok : select mem (blockBytes heap.top) n with
  | none => simp [result, heap.size, ok] at written
  | some hit =>
    obtain ⟨want, order, offset⟩ := hit
    obtain ⟨request, lo, _, topBound, eq, present⟩ := selection_bounds ok
    subst offset
    obtain ⟨hd, first⟩ := selected_free heap topBound present
    have header := (offset_free_bounds heap hd).2
    have fixed : fixedBytes ≤ extent := by
      obtain ⟨a,b⟩ := heap.containsHeap
      omega
    have orderField := head_fits topBound
    simp only [result, heap.size, ok, heap.startWord] at written
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at written
    rcases written with ((rfl | succ) | split) | rfl | rfl | rfl
    · dsimp; omega
    · split at succ
      · exact False.elim (List.not_mem_nil succ)
      · rename_i presentNext
        rw [List.mem_singleton] at succ
        subst w
        have nextMember := (next_free heap (k := order)
          (offset := readLE mem (headField order) 8) first presentNext).1
        have bound := (offset_free_bounds heap nextMember).2
        change heap.start + readLE mem (heap.start + readLE mem (headField order) 8 + 8) 8 + 16 + 8 ≤ extent
        omega
    · obtain ⟨j, js, memWrite⟩ := List.mem_flatMap.mp split
      simp only [List.mem_reverse, List.mem_map, List.mem_range] at js
      obtain ⟨i, lt, rfl⟩ := js
      have lower := (request_some request).1
      have child := (split_fits heap hd (show minimumOrder ≤ i + want by omega)
        (show i + want < order by omega)).2
      have head := head_fits (show i + want < 64 by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memWrite
      rcases memWrite with rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
    · dsimp at header ⊢; omega
    · dsimp at header ⊢; omega
    · dsimp
      unfold heapUsedField fixedBytes at *
      omega

theorem writes_frame (ws : List Write) (mem : Bytes) (a : Nat)
    (outside : ∀ w ∈ ws, a < w.offset ∨ w.offset + w.width ≤ a) :
    ws.foldl (fun bytes write => write.apply bytes) mem a = mem a := by
  induction ws generalizing mem with
  | nil => rfl
  | cons w rest ih =>
    change rest.foldl (fun bytes write => write.apply bytes) (w.apply mem) a = mem a
    rw [ih _ (fun v hv => outside v (List.mem_cons_of_mem w hv))]
    have notInside : ¬ (w.offset ≤ a ∧ a < w.offset + w.width) := by
      have out := outside w (by simp)
      omega
    simp [Write.apply, notInside]

theorem selection_minimal {mem : Bytes} {n top want k offset : Nat}
    (found : select mem (blockBytes top) n = some (want, k, offset)) :
    ∀ j, want ≤ j → j < k → readLE mem (headField j) 8 = noBlock := by
  have ⟨requested, _, place, bound, _, _⟩ := selection_bounds found
  rw [select, requested] at found
  let pred := fun order => decide (want ≤ order ∧ blockBytes order ≤ blockBytes top ∧
    readLE mem (headField order) 8 ≠ noBlock)
  change ((orders.find? pred).bind
    fun order => some (want, order, readLE mem (headField order) 8)) = _ at found
  cases q : orders.find? pred with
  | none => simp [q] at found
  | some hit =>
    simp only [q, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨_, rfl, _⟩ := found
    intro j min order
    have wmin := (request_some requested).1
    have memj := mem_orders.mpr (show minimumOrder ≤ j ∧ j < 64 by omega)
    have skip := earlier_of_find _ ordered_orders q j memj order
    by_cases null : readLE mem (headField j) 8 = noBlock
    · exact null
    · exact False.elim (skip (decide_eq_true ⟨min, block_le_block.mpr (by omega), null⟩))

theorem selection_none_heads {mem : Bytes} {n top want : Nat}
    (requested : requestedOrder n = some want) (maximum : top < 64)
    (none : select mem (blockBytes top) n = none) :
    ∀ j, want ≤ j → j ≤ top → readLE mem (headField j) 8 = noBlock := by
  rw [select, requested] at none
  let pred := fun order => decide (want ≤ order ∧ blockBytes order ≤ blockBytes top ∧
    readLE mem (headField order) 8 ≠ noBlock)
  change ((orders.find? pred).bind
    fun order => some (want, order, readLE mem (headField order) 8)) = Option.none at none
  cases q : orders.find? pred with
  | some hit => simp [q] at none
  | none =>
    intro j lo hi
    have wmin := (request_some requested).1
    have memj := mem_orders.mpr (show minimumOrder ≤ j ∧ j < 64 by omega)
    have skip := List.find?_eq_none.mp q j memj
    by_cases null : readLE mem (headField j) 8 = noBlock
    · exact null
    · exact False.elim (skip (decide_eq_true ⟨lo, block_le_block.mpr hi, null⟩))

end Quic.HeapAlloc
