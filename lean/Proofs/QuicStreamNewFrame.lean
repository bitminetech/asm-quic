import Proofs.QuicStreamNewSelect
import Proofs.QuicHeapAllocWords

namespace Quic.StreamNew

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {l : Layout} {m r : Bytes} {i n d : Nat} {xs : List Nat}

theorem field_zone {q : Request} {w : Write} (h : w ∈ fields l m q i) :
    w.width = 8 ∧ (w.offset = l.base.root ∨
      (l.base.slot i + 8 ≤ w.offset ∧ w.offset + 8 ≤ l.base.slot i + 352)) := by
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

theorem frame (l : Layout) (m r : Bytes) (i a : Nat)
    (slot : a < l.base.slot i ∨ l.base.slot i + StreamAt.stride ≤ a)
    (root : a < l.base.root ∨ l.base.root + 8 ≤ a) :
    install l m r i a = m a := by
  unfold install
  rw [writes_frame]
  · unfold reserve
    exact if_neg (by omega)
  · intro w hw
    have := field_zone hw
    unfold StreamAt.stride at slot
    omega

theorem readFrame (l : Layout) (m r : Bytes) (i a k : Nat)
    (slot : a + k ≤ l.base.slot i ∨ l.base.slot i + 352 ≤ a)
    (root : a + k ≤ l.base.root ∨ l.base.root + 8 ≤ a) :
    readLE (install l m r i) a k = readLE m a k := by
  apply readLE_agree
  intro j hj
  exact frame l m r i _ (by unfold StreamAt.stride; omega) (by omega)

theorem root_before (b : StreamFree.Bounds l.base n) (i : Nat) :
    l.base.root + 8 ≤ l.base.slot i := by
  have := b.root_fit.2.1
  unfold StreamFree.Layout.slot StreamAt.slotOffset
  omega

theorem retained (b : StreamFree.Bounds l.base n) (m r : Bytes) (i : Nat)
    (h : StreamFree.Header l.base m) : StreamFree.Header l.base (install l m r i) := by
  have lo := b.root_fit.1
  unfold fixedBytes at lo
  have hi := root_before b i
  have root : l.base.root = l.base.conn + 2184 := rfl
  have same (a w : Nat) (ok : a + w ≤ l.base.root) :
      readLE (install l m r i) a w = readLE m a w :=
    readFrame l m r i a w (.inl (by omega)) (.inl ok)
  exact ⟨(same _ _ (by unfold ConnAt.metadataOffset; omega)).trans h.connTable,
    (same _ _ (by omega)).trans h.connCount,
    (same _ _ (by unfold StreamAt.metadataOffset; omega)).trans h.streamTable,
    (same _ _ (by omega)).trans h.streamCount, (same _ _ (by omega)).trans h.live⟩

theorem headerPart (b : StreamFree.Bounds l.base n) (m r : Bytes) (i j : Nat) (hj : j < 8) :
    install l m r i (l.base.slot i + j) =
      AllocSlot.liveHeader (readLE m (l.base.slot i) 4) j := by
  unfold install
  rw [writes_frame]
  · simp [reserve, StreamAt.stride, show j < 352 by omega]
  · intro w hw
    have := field_zone hw
    have := root_before b i
    omega

theorem generation (b : StreamFree.Bounds l.base n) (m r : Bytes) (i : Nat) :
    readLE (install l m r i) (l.base.slot i) 4 =
      (readLE m (l.base.slot i) 4 + 1) % 4294967296 := by
  let w : Write := ⟨l.base.slot i, 4, (readLE m (l.base.slot i) 4 + 1) % 4294967296⟩
  refine Eq.trans ?_ ((read_write_eq m w).trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))))
  apply readLE_agree
  intro j hj
  change j < 4 at hj
  rw [headerPart b _ _ _ _ (by omega)]
  simp [w, Write.apply, AllocSlot.liveHeader, hj, show j ≠ 4 by omega,
    EthLib.Base.ByteOrder.toLE, Vector.getD, Nat.shiftRight_eq_div_pow]

theorem live (b : StreamFree.Bounds l.base n) (m r : Bytes) (i : Nat) :
    readLE (install l m r i) (l.base.slot i + 4) 4 = 1 := by
  rw [Carve.read4]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  simp (disch := decide) only [headerPart b]
  simp [AllocSlot.liveHeader, Vector.getD, EthLib.Base.ByteOrder.toLE]

end Quic.StreamNew
