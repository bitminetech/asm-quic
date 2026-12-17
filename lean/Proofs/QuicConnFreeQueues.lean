import Proofs.QuicConnFreeTransfer

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.HeapFree
open Quic.StreamFree (shape advance advance_eq Plan pops)
open Quic.StreamDropRx (StreamSlot heapAfterRelease write_other)

/-- Read frame for the fixed header and the live tables during coalescing. -/
theorem release_read (h : Heap m n) {b : Block} (pick : allocatedBlock h p = some b)
    {pos width : Nat} (ok : pos + width ≤ heapUsedField ∨
      fixedBytes ≤ pos ∧ pos + width ≤ h.start) :
    readLE (after h p) pos width = readLE m pos width := by
  rcases ok with low | middle
  · exact StreamDropRx.release_fixed_below h low
  apply read_unchanged
  intro w hw
  rcases StreamDropRx.release_location h pick hw with small | ⟨_, _, _, large⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by unfold StreamDropRx.InBlock at large; omega)

structure Drained (slot : Nat) {m u : Bytes} {n : Nat} (h : Heap m n) (k : Heap u n)
    (retired : List Nat) : Prop extends Transfer h k retired where
  outside : ∀ pos width, fixedBytes ≤ pos → pos + width ≤ h.start →
    (pos + width ≤ slot ∨ slot + 352 ≤ pos) → readLE u pos width = readLE m pos width

variable {slot : Nat}

theorem Drained.empty (slot : Nat) (h : Heap m n) : Drained slot h h [] :=
  ⟨.refl h, fun _ _ _ _ _ => rfl⟩

theorem Drained.append (a : Drained slot h k xs) (b : Drained slot k g ys) :
    Drained slot h g (xs ++ ys) := by
  refine ⟨a.toTransfer.trans b.toTransfer, fun pos width lo hi diff => ?_⟩
  exact (b.outside pos width lo (by rw [a.start]; exact hi) diff).trans
    (a.outside pos width lo hi diff)

theorem Drained.pop (h : Heap m n) (w : Write)
    (lo : slot ≤ w.offset) (hi : w.offset + w.width ≤ slot + 352)
    (d : Heap (w.apply m) n) (same : Transfer h d []) {b : Block}
    (pick : allocatedBlock d p = some b) :
    Drained slot h (heapAfterRelease d pick) [p] := by
  refine ⟨same.trans (.release d pick), fun pos width first last apart => ?_⟩
  have fit : pos + width ≤ d.start := same.start.symm ▸ last
  exact (release_read d pick (Or.inr ⟨first, fit⟩)).trans
    (write_other _ w _ _ (by unfold WriteApart; omega))

theorem drained_send (path : StreamDrop.Traversal n slot h xs k) : Drained slot h k xs := by
  induction path with
  | nil => exact .empty _ _
  | @cons _ _ h slotOK off rest _ _ pick _ ih =>
    have fit := StreamDrop.head_bounds slotOK
    have same : Transfer h (StreamDrop.heapAfterDetach h slotOK rest) [] :=
      Transfer.edit h (w := StreamDrop.detach slot rest) ⟨fit.1, fit.2.1⟩
    exact (Drained.pop h (StreamDrop.detach slot rest)
      (by simp [StreamDrop.detach, StreamDrop.headField])
      (by simp [StreamDrop.detach, StreamDrop.headField]) _ same pick).append ih

variable {l : StreamFree.Layout} {start : Nat}

theorem drained_receive (s : StreamSlot h l.stream) (q : StreamDropRx.Chain h l.stream xs) :
    ∃ ws last, StreamDropRx.Releases n l.stream m xs ws last ∧
      (∀ w ∈ ws, w.offset + w.width ≤ n) ∧
      Plan l n start (.loop true) m (pops n true (shape h) xs) .index last ∧
      ∃ k : Heap last n, Drained l.stream h k xs := by
  induction xs generalizing m with
  | nil =>
    exact ⟨[], m, .empty m, by simp, .cons (.empty q.head) (.nil _ _), h, .empty _ _⟩
  | cons off rest ih =>
    let d := StreamDropRx.heapAfterDetach h s rest
    obtain ⟨b, pick⟩ := q.allocated off List.mem_cons_self
    have own : allocatedBlock d off = some b := pick
    have nextSlot := StreamDropRx.releasedSlot d (StreamDropRx.detachedSlot h s rest) own
    obtain ⟨ws, last, release, fit, path, k, rem⟩ :=
      ih nextSlot (StreamDropRx.releasedTail h s q own)
    have step : advance n (shape h) off = shape (heapAfterRelease d own) := advance_eq own
    obtain ⟨hd, link⟩ := StreamDropRx.chain_cons_head q
    have room := StreamDropRx.chain_payload_bounds q List.mem_cons_self
    have field := StreamDropRx.head_bounds s
    have same : Transfer h d [] :=
      Transfer.edit h (w := StreamDropRx.detach l.stream rest) ⟨field.1, field.2.1⟩
    refine ⟨StreamDropRx.detach l.stream rest :: (writes d off ++ ws), last,
      .cons d ⟨b, own⟩ release, ?_, ?_, k, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | heapWrite | remaining
      · have := h.containsHeap.2
        change StreamDropRx.headField l.stream + 8 ≤ n
        omega
      · exact writes_fit d w heapWrite
      · exact fit w remaining
    · rw [pops, step]
      exact .cons (.pop (l := l) (m := m) (rx := true) (off := off) (rest := rest)
        hd link room d ⟨b, own⟩) path
    · exact (Drained.pop h (StreamDropRx.detach l.stream rest)
        (by simp [StreamDropRx.detach, StreamDropRx.headField])
        (by simp [StreamDropRx.detach, StreamDropRx.headField]) d same own).append rem

end Quic.ConnFree
