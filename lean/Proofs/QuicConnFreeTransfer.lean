import Reference.QuicConnFree
import Proofs.QuicStreamFreeSchedule

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.HeapFree
open Quic.StreamDropRx (heapAfterRelease released_allocation write_other release_preserves_other_block)
open Quic.StreamFree (shape update advance_eq heapAfterEdit)

/-- The memory needed by pending owners survives each release, including
    descriptor words inside the ring and the next offsets of fragments. -/
structure Transfer {m u : Bytes} {n : Nat} (h : Heap m n) (k : Heap u n)
    (retired : List Nat) : Prop where
  start : k.start = h.start
  top : k.top = h.top
  shapeEq : update n (shape h) retired = shape k
  allocation : ∀ off, (∃ b, allocatedBlock k off = some b) ↔
    off ∉ retired ∧ ∃ b, allocatedBlock h off = some b
  preserve : ∀ {off b}, allocatedBlock h off = some b → off ∉ retired →
    allocatedBlock k off = some b ∧
    ∀ pos width, h.start + b.offset ≤ pos →
      pos + width ≤ h.start + b.offset + blockBytes b.order →
      readLE u pos width = readLE m pos width

theorem Transfer.refl (h : Heap m n) : Transfer h h [] :=
  ⟨rfl, rfl, rfl, fun _ => by simp, fun found _ => ⟨found, fun _ _ _ _ => rfl⟩⟩

theorem Transfer.trans (a : Transfer h k xs) (b : Transfer k g ys) :
    Transfer h g (xs ++ ys) := by
  refine ⟨b.start.trans a.start, b.top.trans a.top, ?_, ?_, ?_⟩
  · unfold update
    rw [List.foldl_append]
    exact (congrArg (fun s => update n s ys) a.shapeEq).trans b.shapeEq
  · intro off
    rw [b.allocation, a.allocation]
    simp only [List.mem_append, not_or, and_assoc, and_left_comm]
  · intro off block pick live
    have left := a.preserve pick (fun hit => live (List.mem_append_left _ hit))
    have right := b.preserve left.1 (fun hit => live (List.mem_append_right _ hit))
    refine ⟨right.1, fun pos width lo hi => ?_⟩
    exact (right.2 pos width (by rw [a.start]; exact lo) (by rw [a.start]; exact hi)).trans
      (left.2 pos width lo hi)

theorem Transfer.edit (h : Heap m n) {w : Write}
    (fit : fixedBytes ≤ w.offset ∧ w.offset + w.width ≤ h.start) :
    Transfer h (heapAfterEdit h fit) [] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro off
    exact ⟨fun found => ⟨by simp, found⟩, fun found => found.2⟩
  · intro off b pick _
    exact ⟨pick, fun pos width lo _ => write_other m w pos width (Or.inl (by omega))⟩

theorem Transfer.release (h : Heap m n) {a : Block}
    (pick : allocatedBlock h p = some a) :
    Transfer h (heapAfterRelease h pick) [p] := by
  refine ⟨rfl, rfl, advance_eq pick, ?_, ?_⟩
  · intro off
    simpa using released_allocation (other := off) h pick
  · intro off b old separate
    obtain ⟨member, live, loc⟩ := allocatedBlock_spec old
    have different : b ≠ a := by
      intro eq
      subst b
      exact separate (List.mem_singleton.mpr (loc.trans (allocatedBlock_spec pick).2.2.symm))
    let k := heapAfterRelease h pick
    obtain ⟨b', now⟩ := (released_allocation (other := off) h pick).mpr
      ⟨by simpa using separate, b, old⟩
    have still : b ∈ k.blocks := by
      let r := coalesce h (h.top - a.order) a.offset a.order
      exact (StreamDropRx.released_allocated h.uniqueBlock r a b live).mpr ⟨member, different⟩
    have location := (allocatedBlock_spec now).2.2
    change off = payloadOffset h.start b'.offset at location
    have eq : b' = b := StreamFree.header_unique k (allocatedBlock_spec now).1 still
      (by unfold payloadOffset at loc location; omega)
    subst b'
    exact ⟨now, fun pos width lo hi =>
      release_preserves_other_block h pick member live different pos width ⟨lo, hi⟩⟩

theorem Transfer.next (a : Transfer h k xs) {b : Block}
    (pick : allocatedBlock h p = some b) (live : p ∉ xs) :
    readLE u p 8 = readLE m p 8 := by
  obtain ⟨member, _, pos⟩ := allocatedBlock_spec pick
  have size := block_min (h.headers b member).1
  apply (a.preserve pick live).2
  all_goals unfold payloadOffset headerBytes at pos; omega

end Quic.ConnFree
