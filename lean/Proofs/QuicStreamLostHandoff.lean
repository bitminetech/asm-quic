import Reference.QuicStreamLost
import Proofs.QuicRangesAddReference
import Proofs.QuicRangesAddOrder

namespace Quic.StreamLost
open Quic.RangesAdd (ByteMemory active readWord plan wellFormed)
open Quic.RangesRemove (count slotAddress)
open EthLib.Base.ByteOrder
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {m n : ByteMemory} {b p i : Nat} {s : State} {q : Request}


def SameList (m n : ByteMemory) (p : Nat) :=
  ∀ i, p ≤ i → i < p+72 → m i = n i

theorem SameList.countEq (h : SameList m n p) : count m p = count n p :=
  congrArg UInt8.toNat (h _ (Nat.le_refl _) (by omega))

theorem SameList.word (h : SameList m n p) (lo : p ≤ i) (hi : i+8 ≤ p+72) :
    readWord m i = readWord n i := by
  unfold readWord
  congr 2
  apply Vector.ext
  intro j w
  simp only [Vector.getElem_ofFn]
  exact h _ (by omega) (by omega)

theorem SameList.entries (h : SameList m n p) (small : count n p ≤ 4) :
    active m p = active n p := by
  unfold active
  rw [h.countEq]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [RangesAdd.entryAt,slotAddress]
  rw [h.word (i := p+8+16*j) (by omega) (by omega),
    h.word (i := p+8+16*j+8) (by omega) (by omega)]

theorem noReject (h : insert s q = true) (small : count m p ≤ 4) :
    (plan (active m p) (lostRange s q)).1 = 0 := by
  simp [insert] at h
  have lt : (lostRange s q).incoming.start < (lostRange s q).incoming.stop := h.2
  have ok : ¬ (((lostRange s q).capacity ≠ 4 ∧ (lostRange s q).capacity ≠ 6) ∨
      (lostRange s q).capacity < (active m p).length ∨
      (lostRange s q).incoming.stop < (lostRange s q).incoming.start) := by
    rw [RangesAdd.active_length]
    exact fun bad => bad.elim (fun x => x.1 rfl)
      (fun more => more.elim (Nat.not_lt.mpr small) (by bv_omega))
  unfold plan
  rw [if_neg ok]
  simp only [if_pos (show (lostRange s q).capacity = 4 from rfl)]
  split <;> rfl

theorem markOutside (m : ByteMemory) (s : State) (q : Request)
    (other : i < b+48 ∨ b+56 ≤ i) : mark m b s q i = m i := by
  unfold mark
  split
  · exact if_neg (by omega)
  · rfl

theorem markSame (m : ByteMemory) (b : Nat) (s : State) (q : Request) :
    SameList (mark m b s q) m (b+128) :=
  fun _ lo _ => markOutside m s q (by omega)

theorem spliceEq (op : RangesAdd.Splice) {c : Nat}
    (small : c ≤ 4) (fits : c + op.first + 1 - op.past ≤ 4) (same : SameList m n p)
    (other : m i = n i) : op.byteAfter m p c i = op.byteAfter n p c i := by
  unfold RangesAdd.Splice.byteAfter
  simp only [slotAddress]
  split
  · rfl
  split
  · exact other
  split
  · rfl
  split
  · rfl
  split
  · apply same
    · omega
    · split <;> omega
  · exact other

structure Prepared (m n : ByteMemory) (b p : Nat) (s : State) (q : Request) : Prop where
  ordered : wellFormed (active m (b+128))
  small : count m (b+128) ≤ 4
  same : SameList n m (b+128)
  args : RangesAdd.requestAt n p = lostRange s q
  needed : insert s q = true

namespace Prepared

theorem status (h : Prepared m n b p s q) :
    (RangesAdd.reference n (b+128) p).1 = 0 := by
  unfold RangesAdd.reference
  rw [h.args,h.same.entries h.small]
  exact noReject h.needed h.small

theorem valid (h : Prepared m n b p s q) :
    let result := (RangesAdd.reference n (b+128) p).2
    count result (b+128) ≤ 4 ∧ wellFormed (active result (b+128)) := by
  have done := RangesAdd.reference_valid_output n (b+128) p
    (fun _ _ => by rw [h.same.entries h.small];exact h.ordered) h.status
  rw [h.args] at done
  exact done

theorem result (h : Prepared m n b p s q) (byte : n i = mark m b s q i) :
    (RangesAdd.reference n (b+128) p).2 i = update m b s q i := by
  unfold RangesAdd.reference update
  rw [h.args,h.same.entries h.small,h.same.countEq,h.needed,if_pos rfl]
  have sound := RangesAdd.plan_sound (active m (b+128)) (lostRange s q)
  generalize plan (active m (b+128)) (lostRange s q) = choice at sound ⊢
  obtain ⟨code,op⟩ := choice
  cases op with
  | none => exact byte
  | some op =>
    simp only [RangesAdd.PlanResultValid,RangesAdd.active_length] at sound
    exact spliceEq op h.small sound.2.2.2.2.2
      (fun j lo hi => (h.same _ lo hi).trans ((markSame m b s q) j lo hi).symm) byte

end Prepared

end Quic.StreamLost
