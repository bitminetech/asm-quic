import Proofs.QuicConnFreeEffects

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


variable {l : Layout} {f : Fields} {ss : List Member} {start : Nat}

theorem Layout.bounds (b : StreamFree.Bounds l.base start) :
    fixedBytes ≤ l.conn ∧ l.conn + 2520 ≤ l.base.table ∧ l.base.table ≤ start ∧
    l.conn % 8 = 0 := by
  have limit := b.extent
  have index := b.ownerBound
  unfold Layout.conn
  unfold StreamFree.Layout.conn StreamFree.Layout.table StreamAt.tableOffset
    ConnAt.tableOffset ConnAt.slotOffset ConnAt.stride fixedBytes at *
  omega

theorem clear_bounds (hit : Effect.clear p ∈ effects l f) :
    l.conn + 712 ≤ p ∧ p + 8 ≤ l.conn + 1736 := by
  have absent : Effect.clear p ∉ f.sentBlocks := by
    unfold Fields.sentBlocks
    split
    · simp
    · split <;> simp
  simp only [effects, List.mem_append, List.flatMap_cons, List.flatMap_nil, spaceEffects,
    List.mem_cons, List.not_mem_nil, Effect.clear.injEq, absent, or_false, false_or,
    reduceCtorEq] at hit
  unfold Layout.ctx Layout.crx Layout.space at hit
  omega

theorem safe (b : StreamFree.Bounds l.base start) : Safe start (effects l f) := by
  intro q hit
  have := Layout.bounds b
  have := clear_bounds hit
  omega

theorem Execute.fixed (r : Execute n h (effects l f) k) (b : StreamFree.Bounds l.base h.start)
    {a w : Nat} (ok : a + w ≤ heapUsedField) : readLE u a w = readLE m a w := by
  apply r.read (Or.inl ok)
  intro q hit
  have := safe b q hit
  unfold heapUsedField fixedBytes at *
  omega

theorem Execute.table (r : Execute n h (effects l f) k) {a w : Nat}
    (lo : fixedBytes ≤ a) (hi : a + w ≤ h.start)
    (keep : a + w ≤ l.conn + 712 ∨ l.conn + 1736 ≤ a) :
    readLE u a w = readLE m a w := by
  apply r.read (Or.inr ⟨lo, hi⟩)
  intro q hit
  have := clear_bounds hit
  omega

theorem Execute.ready (r : Execute n h (effects l f) k) (d : Input l h f ss) :
    Directory l k ss := by
  have tr := r.result.2
  have dir := d.directory
  have b := dir.bounds
  have limits := Layout.bounds b
  have first := dir.header
  have same : ∀ i < l.streams, ∀ off w, off + w ≤ 352 →
      readLE u (l.base.slot i + off) w = readLE m (l.base.slot i + off) w := by
    intro i valid off w fit
    have location := b.slot_fit (i := i) valid
    have start : l.base.table ≤ l.base.slot i := by unfold StreamFree.Layout.slot StreamAt.slotOffset; omega
    apply r.table <;> omega
  refine ⟨by rw [tr.start]; exact b, ⟨?_, ?_, ?_, ?_, ?_⟩, dir.unique,
    dir.links.rebase ?_ ?_, ?_⟩
  · exact (r.fixed b (by decide)).trans first.connTable
  · exact (r.fixed b (by decide)).trans first.connCount
  · exact (r.fixed b (by decide)).trans first.streamTable
  · exact (r.fixed b (by decide)).trans first.streamCount
  · exact (r.table (a := l.conn + 4) (w := 4) (by omega) (by omega) (by omega)).trans first.live
  · exact (r.table (a := l.conn + 2184) (w := 8)
      (by omega) (by omega) (by omega)).trans dir.links.front_eq
  · intro j hit
    have ok := dir.links.valid hit
    exact ⟨same j ok 4 4 (by decide), same j ok 8 8 (by decide), same j ok 24 8 (by decide)⟩
  · intro s member
    have valid := dir.links.valid (List.mem_map.mpr ⟨s, member, rfl⟩)
    have both := dir.queues s member
    have keep : ∀ off ∈ s.blocks, off ∉ (effects l f).flatMap Effect.blocks :=
      fun off hit => apart (as := (effects l f).flatMap Effect.blocks)
        (bs := ss.flatMap Member.blocks) d.separate (List.mem_flatMap.mpr ⟨s, member, hit⟩)
    exact ⟨tr.send both.1 (same s.index valid 72 8 (by decide))
        (fun _ hit => keep _ (List.mem_append_left _ hit)),
      tr.receive both.2 (same s.index valid 304 8 (by decide))
        (fun _ hit => keep _ (List.mem_append_right _ hit))⟩

end Quic.ConnFree
