import Expected.QuicDetectLossDecisions
import Proofs.QuicDetectLossSpanBound

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {s : Option SpanSweep} {now bar : Nat}

def chooseStart (s : Option SpanSweep) (bar now : Address) :=
  if earliestW s = 0 then now
  else if bar = 0 then earliestW s else if bar = lastW s then lastW s else now

theorem crossed_fits (rows : List HistoryEntry) (now : Nat) (fit : now < 2^64) :
    crossed rows now < 2^64 := by
  rcases scanNewestAckMember (rows.takeWhile (fun r => decide (r.timeSent < now))) 0 with
    zero | ⟨p,member,_,eq⟩
  · unfold crossed;rw [zero];decide
  · unfold crossed;rw [eq]
    exact Nat.lt_trans (Quic.DetectLoss.prefixBefore rows now p member) fit

private theorem encode_eq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro equal
    have both := congrArg BitVec.toNat equal
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at both
  · intro equal;rw [equal]

theorem SpanBound.start (valid : SpanBound s now) (finite : now < 2^64) (bound : bar < 2^64) :
    chooseStart s (BitVec.ofNat 64 bar) (BitVec.ofNat 64 now) =
      earliestW (some (stagedSpan s bar now)) := by
  cases s with
  | none => simp [chooseStart,earliestW,stagedSpan,startTime]
  | some old =>
    obtain ⟨positive,first,last,_⟩ := valid old rfl
    have nonzero : BitVec.ofNat 64 old.earliest ≠ 0 :=
      mt (encode_eq (Nat.lt_of_le_of_lt first finite) (by decide : 0 < 2^64)).mp (Nat.ne_of_gt positive)
    have zero : BitVec.ofNat 64 bar = 0 ↔ bar = 0 := encode_eq bound (by decide : 0 < 2^64)
    have same : BitVec.ofNat 64 bar = BitVec.ofNat 64 old.last ↔ old.last = bar :=
      (encode_eq bound (Nat.lt_of_le_of_lt last finite)).trans eq_comm
    change (if BitVec.ofNat 64 old.earliest = 0 then _ else
      if BitVec.ofNat 64 bar = 0 then BitVec.ofNat 64 old.earliest else
      if BitVec.ofNat 64 bar = BitVec.ofNat 64 old.last then BitVec.ofNat 64 old.last
      else BitVec.ofNat 64 now) = BitVec.ofNat 64 (startTime (some old) bar now)
    rw [if_neg nonzero]
    simp only [startTime,zero,same]
    split <;> (try split) <;> rfl

theorem SpanBound.finish (valid : SpanBound s now) (finite : now < 2^64) (bar : Nat) :
    wordMaximum (BitVec.ofNat 64 now - earliestW (some (stagedSpan s bar now)))
      (bestW (some (stagedSpan s bar now))) = bestW (some (extendSpan s bar now)) := by
  have start : startTime s bar now ≤ now := by
    cases s with
    | none => exact Nat.le_refl _
    | some old =>
      obtain ⟨_,lo,hi,_⟩ := valid old rfl
      simp only [startTime]
      split
      · exact lo
      · split
        · exact hi
        · exact Nat.le_refl _
  have best : bestSpan s < 2^64 := by
    cases s with
    | none => exact Nat.zero_lt_succ _
    | some old => exact Nat.lt_of_le_of_lt (valid old rfl).2.2.2 finite
  have sub : BitVec.ofNat 64 now - BitVec.ofNat 64 (startTime s bar now) =
      BitVec.ofNat 64 (now - startTime s bar now) := by
    have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel start)
    rw [BitVec.ofNat_add] at eq
    rw [← eq,BitVec.add_sub_cancel]
  change wordMaximum (BitVec.ofNat 64 now - BitVec.ofNat 64 (startTime s bar now))
    (BitVec.ofNat 64 (bestSpan s)) = BitVec.ofNat 64 (max (bestSpan s) (now-startTime s bar now))
  rw [sub,wordMaximum,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt best,
    Nat.mod_eq_of_lt (by omega : now - startTime s bar now < 2^64)]
  split
  · next lt => rw [Nat.max_eq_right (Nat.le_of_lt lt)]
  · next ge => rw [Nat.max_eq_left (Nat.le_of_not_gt ge)]

end Quic.DetectLoss.Registered
