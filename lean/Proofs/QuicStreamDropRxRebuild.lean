import Proofs.QuicStreamDropRxPush

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

def mergeWrites {m : Bytes} {n : Nat} (h : Heap m n) (ms : List Merge) : List Write :=
  ms.flatMap fun x => unlink h.start x.order (h.freeList x.order) x.removed

theorem encoding_frame {m m' : Bytes} {start k : Nat} {xs : List Nat}
    (enc : ListEncoding m start k xs)
    (head : readLE m' (Quic.HeapAlloc.headField k) 8 = readLE m (Quic.HeapAlloc.headField k) 8)
    (data : ∀ q ∈ xs, ∀ f, 8 ≤ f → f + 8 ≤ 24 →
      readLE m' (start + q + f) 8 = readLE m (start + q + f) 8) :
    ListEncoding m' start k xs := by
  refine ⟨head.trans enc.head, ?_⟩
  intro i q iq
  have qMem := List.mem_of_getElem? iq
  obtain ⟨next, prev⟩ := enc.links i q iq
  exact ⟨(data q qMem 8 (by decide) (by decide)).trans next,
    (data q qMem 16 (by decide) (by decide)).trans prev⟩

theorem unlink_other_orders {m : Bytes} {n : Nat} (h : Heap m n) {k : Nat}
    (kValid : k < 64) {xs : List Nat} (original : ∀ q ∈ xs, q ∈ h.freeList k)
    {before : Bytes} (enc : ListEncoding before h.start k xs) (ms : List Merge)
    (known : ∀ r ∈ ms, Merge.block r ∈ h.blocks ∧ k ≠ r.order) :
    ListEncoding (applyWrites (mergeWrites h ms) before) h.start k xs := by
  apply encoding_frame enc
  · apply read_unchanged
    intro w hw
    obtain ⟨r, rm, wm⟩ := List.mem_flatMap.mp hw
    exact unlink_head_apart h kValid (known r rm).2 wm
  · intro q qMem f lower upper
    apply read_unchanged
    intro w hw
    obtain ⟨r, rm, wm⟩ := List.mem_flatMap.mp hw
    have block := (h.listed k).2.2 q (original q qMem)
    have info := known r rm
    have ap := unlink_links_apart h block info.1 info.2 wm
    unfold WriteApart at ap ⊢
    dsimp at ap
    omega

theorem filter_of_no_merge {k : Nat} {ms : List Merge} {xs : List Nat}
    (different : ∀ r ∈ ms, r.order ≠ k) :
    xs.filter (fun p => !ms.contains ⟨k, p⟩) = xs := by
  apply List.filter_eq_self.mpr
  intro p hp
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  intro found
  exact different ⟨k, p⟩ found rfl

theorem filter_of_merge {k z : Nat} {ms : List Merge} {xs : List Nat}
    (found : (⟨k, z⟩ : Merge) ∈ ms)
    (unique : ∀ r ∈ ms, r.order = k → r = ⟨k, z⟩)
    (distinct : xs.Nodup) :
    xs.filter (fun p => !ms.contains ⟨k, p⟩) = xs.erase z := by
  rw [distinct.erase_eq_filter z]
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne]
  constructor
  · intro absent eq
    subst p
    exact absent found
  · intro absent mem
    exact absent (congrArg Merge.removed (unique ⟨k, p⟩ mem rfl))

theorem unlink_all {m : Bytes} {n : Nat} (h : Heap m n) {k : Nat} (kValid : k < 64)
    (ms : List Merge)
    (known : ∀ r ∈ ms, Merge.block r ∈ h.blocks)
    (unique : ∀ a ∈ ms, ∀ b ∈ ms, a.order = b.order → a = b)
    (orders : (ms.map Merge.order).Nodup)
    (before : Bytes) (enc : ListEncoding before h.start k (h.freeList k)) :
    ListEncoding (applyWrites (mergeWrites h ms) before) h.start k
      ((h.freeList k).filter fun p => !ms.contains ⟨k, p⟩) := by
  induction ms generalizing before with
  | nil =>
    rw [filter_of_no_merge (ms := []) (by simp)]
    exact enc
  | cons x tail ih =>
    have split : applyWrites (mergeWrites h (x :: tail)) before =
        applyWrites (mergeWrites h tail) (applyWrites
          (unlink h.start x.order (h.freeList x.order) x.removed) before) := by
      simp [applyWrites, mergeWrites, List.foldl_append]
    have tailKnown (r : Merge) (hr : r ∈ tail) : Merge.block r ∈ h.blocks :=
      known r (List.mem_cons_of_mem _ hr)
    rw [split]
    by_cases eq : x.order = k
    · have found : (⟨k, x.removed⟩ : Merge) = x := by cases x; simp_all
      have headMem : (⟨x.removed, k, true⟩ : Block) ∈ h.blocks := by
        have hit := known x List.mem_cons_self
        simpa [Merge.block, eq] using hit
      have indexMem : x.removed ∈ h.freeList k := (h.listed k).2.1 _ headMem rfl rfl
      have erased : (h.freeList k).filter (fun p => !(x :: tail).contains ⟨k, p⟩) =
          (h.freeList k).erase x.removed := by
        apply filter_of_merge (found.symm ▸ (List.mem_cons_self : x ∈ x :: tail))
        · intro r rm same
          exact (unique r rm x List.mem_cons_self (same.trans eq.symm)).trans found.symm
        · exact (h.listed k).1
      have once : ListEncoding (applyWrites (unlink h.start x.order (h.freeList x.order) x.removed) before)
          h.start k ((h.freeList k).erase x.removed) := by
        rw [eq]
        exact encoding_erased enc (h.listed k).1 indexMem (unlink_effect h indexMem before)
      have noMore (r : Merge) (mem : r ∈ tail) : k ≠ r.order := by
        intro same
        have left := (List.nodup_cons.mp (show (x.order :: tail.map Merge.order).Nodup from orders)).1
        rw [eq] at left
        exact left (same ▸ List.mem_map.mpr ⟨r, mem, rfl⟩)
      rw [erased]
      exact unlink_other_orders h kValid (fun q m => List.mem_of_mem_erase m) once tail
        (fun r m => ⟨tailKnown r m, noMore r m⟩)
    · have filtered : (h.freeList k).filter (fun p => !(x :: tail).contains ⟨k, p⟩) =
          (h.freeList k).filter (fun p => !tail.contains ⟨k, p⟩) := by
        apply List.filter_congr
        intro p hp
        have ne : (⟨k, p⟩ : Merge) ≠ x := fun e => eq (congrArg Merge.order e).symm
        simp [List.contains_eq_mem, ne]
      rw [filtered]
      apply ih tailKnown (fun a ha b hb => unique a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (List.nodup_cons.mp (show (x.order :: tail.map Merge.order).Nodup from orders)).2
      have preserved := unlink_other_orders h kValid (fun _ m => m) enc [x]
        (by intro q hq; simp at hq; subst q; exact ⟨known x List.mem_cons_self, Ne.symm eq⟩)
      simpa [mergeWrites] using preserved

theorem merge_orders_nodup {m : Bytes} {n : Nat} (h : Heap m n) (fuel off order : Nat) :
    ((coalesce h fuel off order).merges.map Merge.order).Nodup := by
  induction fuel generalizing off order with
  | zero => simp [coalesce]
  | succ f ih =>
    simp only [coalesce]
    split
    · rename_i found
      apply List.nodup_cons.mpr
      refine ⟨?_, ih _ _⟩
      intro mem
      obtain ⟨other, inTail, eq⟩ := List.mem_map.mp mem
      have minOrder := ((coalesce_orders h f (min off (buddyOffset off order))
        (order + 1)).2.2 other inTail).1
      dsimp at eq
      omega
    · simp

theorem push_other_orders {m : Bytes} {n : Nat} (h : Heap m n) {a : Block}
    (aMem : a ∈ h.blocks) (aLive : a.free = false) {k : Nat} (valid : k < 64) {xs : List Nat}
    (before : Bytes) (enc : ListEncoding before h.start k xs) :
    let r := coalesce h (h.top - a.order) a.offset a.order
    k ≠ r.order →
    (∀ q ∈ xs, q ∈ retainedList r h.freeList k) →
    ListEncoding (applyWrites (push h.start (h.freeList r.order) r.offset r.order) before) h.start k xs := by
  intro r different stays
  have hFit := head_fits_heap h valid
  have rFit := head_fits_heap h (Nat.lt_of_le_of_lt (finalOrder_le h aMem) h.maximum)
  apply encoding_frame enc
  · apply read_unchanged
    intro w hw
    rcases push_location hw with ⟨o, wi⟩ | base | ⟨off, old, o, wi⟩
    · unfold WriteApart
      rw [o, wi]
      unfold Quic.HeapAlloc.headField
      omega
    · exact Or.inr (by omega)
    · exact Or.inr (by rw [o]; omega)
  · intro q qMem f lower upper
    apply read_unchanged
    intro w hw
    have kept := stays q qMem
    have afterMem : q ∈ releasedList r h.freeList k := by simpa [releasedList, different] using kept
    have qMem := (retainedList_mem.mp kept).1
    have beforeBlock := (h.listed k).2.2 q qMem
    have qSize : 64 ≤ blockBytes k := block_min (h.headers _ beforeBlock).1
    rcases push_location hw with ⟨o, wi⟩ | base | ⟨off, old, o, wi⟩
    · change Quic.HeapAlloc.headField r.order + 8 ≤ h.start at rFit
      exact Or.inl (by rw [o, wi]; omega)
    · have part : Partition h.top (released r a h.blocks) := released_partition h aMem
      have root : Release.root r ∈ released r a h.blocks := List.mem_cons_self
      have keptBlock := (lists_refine_partition h aLive k q).mp afterMem
      have distinct : (⟨q, k, true⟩ : Block) ≠ Release.root r := fun eq => different (congrArg Block.order eq)
      have apart := part.apart keptBlock root distinct
      have zSize : 64 ≤ blockBytes r.order := block_min (part.aligned _ root).1
      change q + blockBytes k ≤ r.offset ∨ r.offset + blockBytes r.order ≤ q at apart
      unfold WriteApart
      omega
    · have oldBlock := (h.listed r.order).2.2 off old
      have distinct : (⟨q, k, true⟩ : Block) ≠ ⟨off, r.order, true⟩ :=
        fun eq => different (congrArg Block.order eq)
      have apart := blocks_apart h beforeBlock oldBlock distinct
      have otherSize : 64 ≤ blockBytes r.order := block_min (h.headers _ oldBlock).1
      change q + blockBytes k ≤ off ∨ off + blockBytes r.order ≤ q at apart
      unfold WriteApart
      rw [o, wi]
      omega

theorem release_list_encoding {m : Bytes} {n off : Nat} (h : Heap m n) {a : Block}
    (pick : allocatedBlock h off = some a) (k : Nat) (valid : k < 64) :
    let r := coalesce h (h.top - a.order) a.offset a.order
    ListEncoding (after h off) h.start k (releasedList r h.freeList k) := by
  intro r
  obtain ⟨anchor, live, _⟩ := allocatedBlock_spec pick
  let used : Write := ⟨heapUsedField, 8, readLE m heapUsedField 8 - blockBytes a.order⟩
  let M := applyWrites (mergeWrites h r.merges) (used.apply m)
  have accounting : ListEncoding (used.apply m) h.start k (h.freeList k) := by
    apply encoding_frame (heap_list_encoding h valid)
    · apply write_other
      exact Or.inl (by unfold used heapUsedField Quic.HeapAlloc.headField; dsimp; omega)
    · intro q mem f low high
      apply write_other
      have start := h.containsHeap.1
      exact Or.inl (by unfold used heapUsedField fixedBytes at *; dsimp; omega)
  have erased : ListEncoding M h.start k (retainedList r h.freeList k) :=
    unlink_all h valid r.merges
      (fun r mem => ((coalesce_orders h (h.top - a.order) a.offset a.order).2.2 r mem).2.2)
      (fun _ ha _ hb eq => merge_unique_order h (h.top - a.order) a.offset a.order ha hb eq)
      (merge_orders_nodup h (h.top - a.order) a.offset a.order)
      (used.apply m) accounting
  have afterEq : after h off = applyWrites (push h.start (h.freeList r.order) r.offset r.order) M := by
    unfold after applyWrites M
    rw [released_writes h pick]
    simp [used, mergeWrites, applyWrites, r, List.foldl_append]
  rw [afterEq]
  by_cases eq : k = r.order
  · subst k
    rw [releasedList, if_pos rfl]
    have filtered : retainedList r h.freeList r.order = h.freeList r.order := by
      apply filter_of_no_merge
      intro x xm eq
      have lower := ((coalesce_orders h (h.top - a.order) a.offset a.order).2.2 x xm).2.1
      change x.order < r.order at lower
      omega
    rw [filtered] at erased
    exact push_encoding h anchor live M erased
  · rw [releasedList, if_neg eq]
    exact push_other_orders h anchor live valid M erased eq (fun p mem => mem)

end Quic.StreamDropRx
