import Proofs.QuicStreamDropRxPartition

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

theorem erase_merges_mem {ms : List Merge} {bs : List Block} (distinct : bs.Nodup)
    (b : Block) :
    b ∈ ms.foldl (fun bs m => bs.erase (Merge.block m)) bs ↔
      b ∈ bs ∧ ∀ m ∈ ms, b ≠ Merge.block m := by
  induction ms generalizing bs with
  | nil => simp
  | cons m rest ih =>
    simp only [List.foldl_cons, ih (List.Nodup.erase _ distinct),
      List.Nodup.mem_erase_iff distinct, List.mem_cons]
    constructor
    · rintro ⟨⟨first, found⟩, tail⟩
      exact ⟨found, fun x hx => hx.elim (fun eq => eq ▸ first) (tail x)⟩
    · rintro ⟨found, all⟩
      exact ⟨⟨all m (.inl rfl), found⟩, fun x hx => all x (.inr hx)⟩

def released (r : Release) (a : Block) (bs : List Block) : List Block :=
  Release.root r :: Release.remaining r (bs.erase a)

theorem released_mem {bs : List Block} (distinct : bs.Nodup) (r : Release) (a b : Block) :
    b ∈ released r a bs ↔
      b = Release.root r ∨ b ≠ a ∧ b ∈ bs ∧ ∀ m ∈ r.merges, b ≠ Merge.block m := by
  simp [released, Release.remaining, erase_merges_mem (List.Nodup.erase _ distinct),
    List.Nodup.mem_erase_iff distinct, and_assoc]

theorem released_partition {m : Bytes} {n : Nat} (h : Heap m n) {b : Block}
    (member : b ∈ h.blocks) :
    let r := coalesce h (h.top - b.order) b.offset b.order
    Partition h.top (released r b h.blocks) := by
  have fits := (h.headers b member).2.1
  exact coalesce_partition (heap := h) (h.top - b.order) (Heap.partition h) b member
    (by omega) (fun _ m _ _ => m)

theorem released_allocated {bs : List Block} (distinct : bs.Nodup) (r : Release)
    (a b : Block) (allocated : b.free = false) :
    b ∈ released r a bs ↔ b ∈ bs ∧ b ≠ a := by
  rw [released_mem distinct r a b]
  have notRoot : b ≠ Release.root r := by
    intro eq
    rw [eq] at allocated
    cases allocated
  constructor
  · rintro (root | ⟨ne, m, _⟩)
    · exact False.elim (notRoot root)
    · exact ⟨m, ne⟩
  · rintro ⟨m, ne⟩
    apply Or.inr
    refine ⟨ne, m, ?_⟩
    intro i _ eq
    rw [eq] at allocated
    cases allocated

theorem merge_order_at {m : Bytes} {n : Nat} (h : Heap m n) (fuel off order : Nat)
    {i : Nat} {merge : Merge} (hit : (coalesce h fuel off order).merges[i]? = some merge) :
    merge.order = order + i := by
  induction fuel generalizing off order i with
  | zero => simp [coalesce] at hit
  | succ f ih =>
    simp only [coalesce] at hit
    split at hit
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
        rw [← hit]
        rfl
      | succ i =>
        simp only [List.getElem?_cons_succ] at hit
        have orderEq := ih _ _ hit
        omega
    · simp at hit

theorem merge_unique_order {m : Bytes} {n : Nat} (h : Heap m n) (fuel off order : Nat)
    {a b : Merge} (ma : a ∈ (coalesce h fuel off order).merges)
    (mb : b ∈ (coalesce h fuel off order).merges) (same : a.order = b.order) : a = b := by
  obtain ⟨i, ia⟩ := List.getElem?_of_mem ma
  obtain ⟨j, jb⟩ := List.getElem?_of_mem mb
  have ha := merge_order_at h fuel off order ia
  have hb := merge_order_at h fuel off order jb
  have e : i = j := by omega
  subst j
  exact Option.some.inj (ia.symm.trans jb)

def retainedList (r : Release) (lists : Nat → List Nat) (order : Nat) : List Nat :=
  (lists order).filter fun p => !r.merges.contains ⟨order, p⟩

def releasedList (r : Release) (lists : Nat → List Nat) (order : Nat) : List Nat :=
  if order = r.order then r.offset :: lists order else retainedList r lists order

theorem retainedList_mem {r : Release} {lists : Nat → List Nat} {order off : Nat} :
    off ∈ retainedList r lists order ↔ off ∈ lists order ∧ ⟨order, off⟩ ∉ r.merges := by
  simp [retainedList, List.contains_eq_mem]

theorem would_not_remove {m : Bytes} {n : Nat} (h : Heap m n) (fuel off order p : Nat) :
    let r := coalesce h fuel off order
    ⟨r.order, p⟩ ∉ r.merges := by
  intro r hi
  have strict := ((coalesce_orders h fuel off order).2.2 ⟨r.order, p⟩ hi).2.1
  exact Nat.lt_irrefl _ strict

theorem merge_eq_of_block_eq {m : Merge} {order off : Nat}
    (eq : Merge.block m = ⟨off, order, true⟩) : m = ⟨order, off⟩ := by
  cases m
  simp [Merge.block, Block.mk.injEq, Merge.mk.injEq] at *
  exact ⟨eq.2, eq.1⟩

theorem lists_refine_partition {mem : Bytes} {n : Nat} (h : Heap mem n) {b : Block}
    (allocated : b.free = false) (k off : Nat) :
    let r := coalesce h (h.top - b.order) b.offset b.order
    off ∈ releasedList r h.freeList k ↔ (⟨off, k, true⟩ : Block) ∈ released r b h.blocks := by
  intro r
  have notAnchor : (⟨off, k, true⟩ : Block) ≠ b := by
    intro e
    rw [← e] at allocated
    cases allocated
  have old : off ∈ h.freeList k ↔ (⟨off, k, true⟩ : Block) ∈ h.blocks :=
    ⟨(h.listed k).2.2 off, fun hb => (h.listed k).2.1 _ hb rfl rfl⟩
  have noMerge : (∀ m ∈ r.merges, (⟨off, k, true⟩ : Block) ≠ Merge.block m) ↔
      ⟨k, off⟩ ∉ r.merges := by
    constructor
    · intro hyp mem
      exact hyp _ mem rfl
    · intro hyp m mm same
      exact hyp (merge_eq_of_block_eq same.symm ▸ mm)
  rw [released_mem h.uniqueBlock, noMerge]
  simp only [ne_eq] at notAnchor ⊢
  simp only [notAnchor, Release.root, Block.mk.injEq, and_true]
  by_cases eq : k = r.order
  · subst k
    simp [releasedList, old, would_not_remove h (h.top - b.order) b.offset b.order off, r]
  · simp [releasedList, eq, retainedList_mem, old]

theorem releasedList_nodup {m : Bytes} {n : Nat} (h : Heap m n) {a : Block}
    (allocated : a.free = false) (member : a ∈ h.blocks) (k : Nat) :
    let r := coalesce h (h.top - a.order) a.offset a.order
    (releasedList r h.freeList k).Nodup := by
  intro r
  have disjoint := (released_partition h member).nodup
  change (released r a h.blocks).Nodup at disjoint
  by_cases eq : k = r.order
  · subst k
    simp only [releasedList, if_true]
    refine List.nodup_cons.mpr ⟨?_, (h.listed r.order).1⟩
    intro old
    have found := (h.listed r.order).2.2 r.offset old
    have rootWasNotAnchor : Release.root r ≠ a := by
      intro e
      rw [← e] at allocated
      cases allocated
    have rootSurvived : Release.root r ∈ Release.remaining r (h.blocks.erase a) := by
      apply (erase_merges_mem (List.Nodup.erase _ h.uniqueBlock) _).mpr
      refine ⟨(List.Nodup.mem_erase_iff h.uniqueBlock).mpr ⟨rootWasNotAnchor, found⟩, ?_⟩
      intro m hm e
      exact would_not_remove h (h.top - a.order) a.offset a.order r.offset
        (merge_eq_of_block_eq e.symm ▸ hm)
    exact (List.nodup_cons.mp disjoint).1 rootSurvived
  · simp only [releasedList, if_neg eq, retainedList]
    exact List.filter_sublist.nodup (h.listed k).1

end Quic.StreamDropRx
