import Reference.QuicStreamAdvance
import Proofs.QuicStreamDropReference

namespace Quic.StreamAdvance
open Quic.HeapAlloc Quic.RangesAdd Quic.RangesRemove
open Quic.StreamDropRx (readLE_agree read_write_eq readLE_bound)

theorem wordLE (m : Bytes) (a : Nat) :
    readWord m a = BitVec.ofNat 64 (readLE m a 8) := rfl

theorem wordNat (m : Bytes) (a : Nat) : (readWord m a).toNat = readLE m a 8 := by
  rw [wordLE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show readLE m a 8 < 2^64 from readLE_bound m a 8)]

theorem size_pending (s : Nat) (m : Bytes) :
    (pending s m).length = count m (ranges s) := by simp [pending, active]

theorem at_pending (s : Nat) (m : Bytes) (i : Nat) (hi : i < (pending s m).length) :
    (pending s m)[i] = entryAt m (slotAddress (ranges s) i) := by
  simp [pending, active]

theorem bump_above (s : Nat) (m : Bytes) (v : BitVec 64) {a : Nat}
    (hi : ranges s ≤ a) : (bump s v).apply m a = m a := by
  unfold ranges at hi
  simp only [bump, frontierField, Write.apply, if_neg (show ¬ (s+112 ≤ a ∧ a < s+112+8) by omega)]

theorem count_bump (s : Nat) (m : Bytes) (v : BitVec 64) :
    count ((bump s v).apply m) (ranges s) = count m (ranges s) := by
  unfold count
  rw [bump_above s m v (Nat.le_refl _)]

theorem count_pop {s : Nat} {m : Bytes} (v : BitVec 64)
    (lo : 0 < count m (ranges s)) (hi : count m (ranges s) ≤ 6) :
    count (pop s m v) (ranges s) = count m (ranges s) - 1 := by
  change ((pop s m v) (ranges s)).toNat = _
  simp only [pop, byteAfter, count_bump, RangesRemove.status, if_pos (And.intro hi lo),
    if_true]
  change (count m (ranges s) - 1) % 256 = _
  omega

theorem pop_shift {s : Nat} {m : Bytes} (v : BitVec 64)
    (hi : count m (ranges s) ≤ 6) {i : Nat} (ix : i + 1 < count m (ranges s)) :
    entryAt (pop s m v) (slotAddress (ranges s) i) =
      entryAt m (slotAddress (ranges s) (i + 1)) := by
  have lo : 0 < count m (ranges s) := by omega
  have move (k : Nat) (hk : k ≤ 8) :
      readLE (pop s m v) (slotAddress (ranges s) i + k) 8 =
      readLE m (slotAddress (ranges s) (i+1) + k) 8 := by
    apply readLE_agree
    intro j hj
    simp only [pop, byteAfter, count_bump, RangesRemove.status, if_pos (And.intro hi lo),
      if_true, slotAddress]
    rw [if_neg (by omega), if_pos (by omega), bump_above s m v (by omega)]
    congr 1
    omega
  unfold entryAt
  simp only [wordLE, move 8 (by decide), show readLE (pop s m v) (slotAddress (ranges s) i) 8 =
    readLE m (slotAddress (ranges s) (i+1)) 8 from move 0 (by decide)]

theorem pop_pending {s : Nat} {m : Bytes} {r : Interval} {rs : List Interval}
    (v : BitVec 64) (entries : pending s m = r :: rs) (hi : count m (ranges s) ≤ 6) :
    pending s (pop s m v) = rs := by
  have len := size_pending s m
  rw [entries, List.length_cons] at len
  have lo : 0 < count m (ranges s) := by omega
  apply List.ext_getElem
  · rw [size_pending, count_pop v lo hi]
    omega
  · intro i h j
    have valid : i+1 < (pending s m).length := by rw [entries, List.length_cons]; omega
    rw [at_pending, pop_shift v hi (by omega), ← at_pending s m (i+1) valid]
    simp [entries]

theorem pop_frontier (s : Nat) (m : Bytes) (v : BitVec 64) :
    frontier s (pop s m v) = v := by
  have unchanged : readLE (pop s m v) (frontierField s) 8 =
      readLE ((bump s v).apply m) (frontierField s) 8 := by
    apply readLE_agree
    intro j hj
    simp only [pop, byteAfter, frontierField, ranges, slotAddress]
    split
    · rw [if_neg (by omega), if_neg (by omega)]
    · rfl
  have val := read_write_eq m (bump s v)
  change readLE _ (frontierField s) 8 = v.toNat % 256^8 at val
  rw [Nat.mod_eq_of_lt (show v.toNat < 256^8 from v.isLt)] at val
  rw [frontier, wordLE, unchanged, val]
  simp

theorem consume_drain (s : Nat) (rs : List Interval) (m : Bytes)
    (entries : pending s m = rs) (hi : rs.length ≤ 6) :
    let out := consume s m (frontier s m) rs
    (frontier s out, pending s out) = StreamAcknowledged.drain (frontier s m) rs := by
  induction rs generalizing m with
  | nil => simp [consume, StreamAcknowledged.drain, entries]
  | cons r rs ih =>
    simp only [consume, StreamAcknowledged.drain]
    split
    · let v := if frontier s m ≤ r.stop then r.stop else frontier s m
      have h : count m (ranges s) ≤ 6 := by rw [← size_pending, entries]; exact hi
      have result := ih _ (pop_pending v entries h) (by simp at hi; omega)
      simp only [pop_frontier] at result
      exact result
    · simp [entries]

theorem drain_exact {s : Nat} {m : Bytes} (hi : count m (ranges s) ≤ 6) :
    (frontier s (drained s m), pending s (drained s m)) =
      StreamAcknowledged.drain (frontier s m) (pending s m) :=
  consume_drain s _ m rfl (by rw [size_pending]; exact hi)

end Quic.StreamAdvance
