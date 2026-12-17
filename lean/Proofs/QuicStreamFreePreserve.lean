import Proofs.QuicStreamFreeDirectory

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

theorem Links.valid (h : Links l m p xs) (mem : i ∈ xs) : i < l.streams := by
  induction h with
  | nil => cases mem
  | cons _ ok _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | ht
    · exact ok
    · exact ih ht

def Protected (l : Layout) (a w : Nat) : Prop :=
  a + w ≤ heapUsedField ∨
  (fixedBytes ≤ a ∧ a + w ≤ l.table) ∨
  ∃ j < l.streams, l.slot j ≤ a ∧ a + w ≤ l.slot j + 32

theorem Protected.fit {a w : Nat} (b : Bounds l start) (h : Protected l a w) :
    a + w ≤ heapUsedField ∨ (fixedBytes ≤ a ∧ a + w ≤ start) := by
  rcases h with small | middle | ⟨j, ok, lo, hi⟩
  · exact Or.inl small
  · have := b.extent
    exact Or.inr (by omega)
  · have := b.slot_fit ok
    exact Or.inr (by omega)

theorem Directory.transport (d : Directory l m start)
    (keep : ∀ a w, Protected l a w → readLE out a w = readLE m a w) :
    Directory l out start := by
  have root := d.bounds.root_fit
  refine ⟨d.bounds, ⟨?_, ?_, ?_, ?_, ?_⟩, d.unique, d.links.rebase ?_ ?_⟩
  · exact (keep _ _ (Or.inl (by decide))).trans d.header.connTable
  · exact (keep _ _ (Or.inl (by decide))).trans d.header.connCount
  · exact (keep _ _ (Or.inl (by decide))).trans d.header.streamTable
  · exact (keep _ _ (Or.inl (by decide))).trans d.header.streamCount
  · refine (keep _ _ (Or.inr (Or.inl ?_))).trans d.header.live
    unfold Layout.root Layout.conn ConnAt.slotOffset ConnAt.tableOffset fixedBytes at *
    omega
  · exact (keep _ _ (Or.inr (Or.inl ⟨root.1, root.2.1⟩))).trans d.links.front_eq
  · intro j hj
    have ok := d.links.valid hj
    refine ⟨keep _ _ (Or.inr (Or.inr ⟨j, ok, ?_⟩)),
      keep _ _ (Or.inr (Or.inr ⟨j, ok, ?_⟩)), keep _ _ (Or.inr (Or.inr ⟨j, ok, ?_⟩))⟩
    all_goals simp [Layout.next]

theorem Directory.detach (d : Directory l m start) (w : Write)
    (lo : l.stream + 32 ≤ w.offset) (hi : w.offset + w.width ≤ l.stream + 352) :
    Directory l (w.apply m) start := by
  apply d.transport
  intro a width h
  apply write_other
  unfold WriteApart
  have root := d.bounds.root_fit
  have table : l.table ≤ l.stream := by
    unfold Layout.stream Layout.slot StreamAt.slotOffset
    omega
  rcases h with small | middle | ⟨j, _, lower, upper⟩
  · unfold fixedBytes heapUsedField at *
    omega
  · omega
  · unfold Layout.stream Layout.slot StreamAt.slotOffset StreamAt.stride at *
    omega

theorem Directory.release {heap : Heap m n} {off : Nat} {block : Block}
    (d : Directory l m heap.start) (pick : allocatedBlock heap off = some block) :
    Directory l (after heap off) heap.start := by
  apply d.transport
  intro a width h
  rcases h.fit d.bounds with small | medium
  · exact StreamDropRx.release_fixed_below heap small
  apply read_unchanged
  intro w hw
  rcases StreamDropRx.release_location heap pick hw with small | ⟨_, _, _, large⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by unfold StreamDropRx.InBlock at large; omega)

theorem Directory.send {ws : List Write} (d : Directory l m start)
    (base : readLE m heapOffsetField 8 = start)
    (path : StreamDrop.Releases n l.stream m xs ws out) :
    Directory l out start ∧ readLE out l.stream 4 = readLE m l.stream 4 := by
  induction path with
  | empty => exact ⟨d, rfl⟩
  | @cons mem off rest _ _ heap own _ ih =>
    have slot := d.bounds.slot_fit (Links.locate d.links).2.1
    change fixedBytes ≤ l.stream ∧ _ at slot
    let w := StreamDrop.detach l.stream rest
    have same : heap.start = start := by
      rw [← heap.startWord]
      refine (write_other mem w _ _ ?_).trans base
      right
      change heapOffsetField + 8 ≤ l.stream + 72
      unfold fixedBytes heapOffsetField at *
      omega
    have step : Directory l (w.apply mem) heap.start := by
      rw [same]
      exact d.detach w (by simp [w, StreamDrop.detach, StreamDrop.headField])
        (by simp [w, StreamDrop.detach, StreamDrop.headField])
    obtain ⟨b, pick⟩ := own
    have post := step.release pick
    obtain ⟨dir, eq⟩ := ih (same ▸ post) ((StreamDropRx.heapAfterRelease heap pick).startWord.trans same)
    have gen := StreamDropRx.release_preserves_stream heap step.slot pick (pos := l.stream)
      (width := 4) (by simp [StreamDropRx.streamBytes])
    exact ⟨dir, eq.trans (gen.trans (write_other mem w _ _
      (Or.inr (by simp [w, StreamDrop.detach, StreamDrop.headField]))))⟩

theorem Directory.receive {ws : List Write} (d : Directory l m start)
    (base : readLE m heapOffsetField 8 = start)
    (path : StreamDropRx.Releases n l.stream m xs ws out) :
    Directory l out start ∧ readLE out l.stream 4 = readLE m l.stream 4 := by
  induction path with
  | empty => exact ⟨d, rfl⟩
  | @cons mem off rest _ _ heap own _ ih =>
    have slot := d.bounds.slot_fit (Links.locate d.links).2.1
    change fixedBytes ≤ l.stream ∧ _ at slot
    let w := StreamDropRx.detach l.stream rest
    have same : heap.start = start := by
      rw [← heap.startWord]
      refine (write_other mem w _ _ ?_).trans base
      right
      change heapOffsetField + 8 ≤ l.stream + 304
      unfold fixedBytes heapOffsetField at *
      omega
    have step : Directory l (w.apply mem) heap.start := by
      rw [same]
      exact d.detach w (by simp [w, StreamDropRx.detach, StreamDropRx.headField])
        (by simp [w, StreamDropRx.detach, StreamDropRx.headField])
    obtain ⟨b, pick⟩ := own
    have post := step.release pick
    obtain ⟨dir, eq⟩ := ih (same ▸ post) ((StreamDropRx.heapAfterRelease heap pick).startWord.trans same)
    have gen := StreamDropRx.release_preserves_stream heap step.slot pick (pos := l.stream)
      (width := 4) (by simp [StreamDropRx.streamBytes])
    exact ⟨dir, eq.trans (gen.trans (write_other mem w _ _
      (Or.inr (by simp [w, StreamDropRx.detach, StreamDropRx.headField]))))⟩

end Quic.StreamFree
