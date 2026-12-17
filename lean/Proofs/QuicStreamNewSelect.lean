import Reference.QuicStreamNew
import Proofs.QuicAllocSlotReference
import Proofs.QuicStreamFreePreserve

namespace Quic.StreamNew

open Quic.HeapAlloc
open Quic.StreamDropRx (readLE_agree)

variable {l : Layout} {m r : Bytes} {i n d : Nat} {xs : List Nat}

theorem availability (l : Layout) (m : Bytes) (i : Nat) :
    AllocSlot.available (table l m) StreamAt.stride i =
      (readLE m (l.base.slot i + 4) 4 == 0) := by
  unfold AllocSlot.available
  apply congrArg (· == 0)
  apply readLE_agree
  intro j _
  simp only [table, StreamFree.Layout.slot, StreamAt.slotOffset, Nat.add_assoc]

theorem exhausted : selected l m = none ↔ ¬ enough l m := by
  simp [selected, AllocSlot.select_none_iff, availability, enough]

theorem first (h : selected l m = some d) :
    ∃ i, d = i * StreamAt.stride ∧ i < l.count ∧
      readLE m (l.base.slot i + 4) 4 = 0 ∧ ∀ j < i, readLE m (l.base.slot j + 4) 4 ≠ 0 := by
  obtain ⟨i, off, valid, unused, prior⟩ := AllocSlot.select_spec _ _ _ _ h
  refine ⟨i, off, valid, ?_, ?_⟩
  · simpa [availability] using unused
  · simpa [availability] using prior

theorem failure (h : ¬ enough l m) : status l m = 1 ∧ result l m r = m := by
  rw [status, result, exhausted.mpr h]
  exact ⟨rfl, rfl⟩

theorem success (h : enough l m) : status l m = 0 ∧
    ∃ i < l.count, selected l m = some (i * StreamAt.stride) ∧ result l m r = install l m r i := by
  cases pick : selected l m with
  | none => exact absurd h (exhausted.mp pick)
  | some d =>
    obtain ⟨i, rfl, valid, _⟩ := first pick
    refine ⟨by rw [status, pick]; rfl, i, valid, rfl, ?_⟩
    simp only [result, pick, Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]

theorem fresh (input : Input l n m r xs) (free : readLE m (l.base.slot i + 4) 4 = 0) :
    i ∉ xs := by
  intro member
  obtain ⟨a, b, rfl⟩ := List.append_of_mem member
  have live := (StreamFree.Links.locate input.links).2.2.1
  omega

end Quic.StreamNew
