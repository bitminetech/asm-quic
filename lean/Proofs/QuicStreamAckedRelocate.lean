import Proofs.QuicStreamAckedView

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes)
open Quic.StreamAdvance
open Quic.RangesAdd (readWord active entryAt Interval plan Splice wellFormed)
open Quic.RangesRemove (count slotAddress)

variable {m u v : Bytes} {p : Buffers} {s : Nat} {r : Interval} {xs : List Interval}

theorem absolute_word (m : Bytes) (p : Buffers) (i : Nat) :
    readWord m (p.state.toNat+i) = readWord (stateBytes m p) i := by
  rw [wordLE,wordLE]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro j _
  unfold stateBytes
  rw [Nat.add_assoc]

theorem absolute_active (m : Bytes) (p : Buffers) (i : Nat) :
    active m (p.state.toNat+i) = active (stateBytes m p) i := by
  unfold active
  have cnt : count m (p.state.toNat+i) = count (stateBytes m p) i := rfl
  rw [cnt]
  apply List.map_congr_left
  intro j _
  simp only [entryAt,slotAddress,Nat.add_assoc,absolute_word]

theorem absolute_splice (m : Bytes) (p : Buffers) (op : Splice) (base c : Nat) :
    stateBytes (op.byteAfter m (p.state.toNat+base) c) p =
      op.byteAfter (stateBytes m p) base c := by
  funext i
  simp only [stateBytes,Splice.byteAfter,slotAddress,Nat.add_assoc,Nat.add_left_cancel_iff,
    Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

theorem View.samePending (h : View p u m) (fit : s+304 ≤ p.extent)
    (small : count m (ranges s) ≤ 6) :
    StreamAdvance.pending s u = StreamAdvance.pending s m := by
  apply pending_same small
  · unfold count
    rw [h _ (by unfold ranges; omega)]
  · intro i _ hi
    exact h i (by omega)

theorem View.splice (h : View p u m) (fit : s+304 ≤ p.extent) (op : Splice)
    {c : Nat} (small : c ≤ 6) :
    View p (op.byteAfter u (ranges s) c) (op.byteAfter m (ranges s) c) := by
  intro i hi
  simp only [Splice.byteAfter,slotAddress,ranges]
  split
  · rfl
  split
  · exact h _ hi
  split
  · rfl
  split
  · rfl
  split
  · apply h
    split <;> omega
  · exact h _ hi

theorem rejected_plan (reject : (plan xs ⟨r,6⟩).1 = 1) :
    (plan xs ⟨r,6⟩).2 = none := by
  unfold plan at *
  dsimp only at *
  split at reject
  · simp at reject
  next bad =>
    rw [if_neg bad]
    split at reject
    · simp at reject
    next no => rw [if_neg no]; rfl

theorem View.add (h : View p u m) (fit : s+304 ≤ p.extent)
    (eq : pending s m = xs) (wf : wellFormed xs) (size : xs.length ≤ 6) (valid : r.start ≤ r.stop) :
    View p (StreamAcked.add u s r) (StreamAcked.add m s r) := by
  have cnt : count m (ranges s) = xs.length := by rw [← size_pending,eq]
  have same : count u (ranges s) = count m (ranges s) := by
    unfold count
    rw [h _ (by unfold ranges; omega)]
  unfold StreamAcked.add
  rw [h.samePending fit (by omega),eq,same,cnt]
  by_cases reject : (plan xs ⟨r,6⟩).1 = 1
  · rw [rejected_plan reject]
    exact h
  obtain ⟨approved,_,_⟩ := accepted wf valid size reject
  rw [approved]
  exact h.splice fit _ size

end Quic.StreamAcked.Registered
