import Requirements.QuicRecordGone
import Init.Data.BitVec.Bitblast

namespace Quic.RecordGone

theorem status_ok (runFrame : Bytes → FrameCall → Bytes) (state input : Bytes) :
    (retire runFrame state input).2 = 0 := rfl

theorem call_count (state : Bytes) (req : Request) :
    (frameCalls state req).length = frameCount (info state req) := by
  simp [frameCalls]

theorem calls_in_order (state : Bytes) (req : Request) (index : Nat)
    (h : index < (frameCalls state req).length) :
    ExpectedFrameAt state req index (frameCalls state req)[index] := by
  simp [frameCalls, ExpectedFrameAt]

theorem frame_in_record (state input : Bytes) (stateSize index : Nat)
    (h : Entry state input stateSize)
    (k : index < (frameCalls state (request input)).length) :
    let call := (frameCalls state (request input))[index]
    Inside stateSize call.reference 16 := by
  let req := request input
  have ordered := (calls_in_order state req index k).2.2.1
  rw [call_count] at k
  obtain ⟨_, _, _, _, _, _, _, ⟨aligned, extent⟩, _, _, _, _, _, _, _, _, _, maxFrames⟩ := h
  simp only
  rw [ordered]
  dsimp [req] at *
  constructor <;> omega

private theorem putWord_preserves (bytes : Bytes) (offset value i : Nat)
    (h : i < offset ∨ offset + 8 ≤ i) :
    putWord bytes offset value i = bytes i := by
  simp [putWord, show ¬ (offset ≤ i ∧ i < offset + 8) by omega]

/-- Reads of outside bytes agree with the entry state after local accounting. -/
theorem account_preserves (state : Bytes) (req : Request) (i : Nat)
    (record : i < req.record + 16 ∨ req.record + 24 ≤ i)
    (flight : i < flightOffset req ∨ flightOffset req + 8 ≤ i)
    (eliciting : let off := elicitingOffset req (info state req)
                 i < off ∨ off + 8 ≤ i) :
    account state req i = state i := by
  unfold account
  split
  · rw [putWord_preserves _ _ _ _ eliciting]
    split
    · rw [putWord_preserves _ _ _ _ flight, putWord_preserves _ _ _ _ (by omega)]
    · rw [putWord_preserves _ _ _ _ (by omega)]
  · split
    · rw [putWord_preserves _ _ _ _ flight, putWord_preserves _ _ _ _ (by omega)]
    · rw [putWord_preserves _ _ _ _ (by omega)]

/-- The mask used by all three ISAs implements the reference's live-bit
subtraction on a live record. -/
theorem clear_word (word : BitVec 64) (live : flag word.toNat 0 = true) :
    word &&& 0xfffffffffeffffff#64 = BitVec.ofNat 64 (word.toNat - 2^24) := by
  have liveNat : word.toNat / 2^24 % 2 = 1 := by simpa [flag] using live
  have liveBit : word >>> 24 &&& 1 = 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (word.toNat / 2^24) &&& (2^1 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact liveNat
  have enough : 2^24 ≤ word.toNat := by omega
  have mask : word &&& 0xfffffffffeffffff#64 = word - 0x1000000#64 := by
    have at24 : word.getLsbD 24 = true := by
      have h := congrArg (fun x : BitVec 64 => x.getLsbD 0) liveBit
      simpa using h
    let bit := 0x1000000#64
    have single (i : Nat) (hi : i < 64) : bit.getLsbD i = decide (24 = i) := by
      change (BitVec.ofNat 64 (2^24)).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [hi]
    have only : word &&& bit = bit := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, single i hi]
      by_cases h : i = 24
      · simp [h, at24]
      · simp [Ne.symm h]
    have disjoint : (word &&& ~~~bit) &&& bit = 0 := by
      rw [BitVec.and_assoc, BitVec.and_comm (~~~bit), BitVec.and_not_self]
      exact BitVec.and_zero
    have joined : (word &&& ~~~bit) + bit = word := by
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
      calc
        _ = (word &&& ~~~bit) ||| (word &&& bit) :=
          congrArg (fun x => (word &&& ~~~bit) ||| x) only.symm
        _ = word := by rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]
    have complement : ~~~bit = 0xfffffffffeffffff#64 := by decide +kernel
    rw [← complement]
    change word &&& ~~~bit = word - bit
    rw [← BitVec.add_sub_cancel (word &&& ~~~bit) bit, joined]
  rw [mask]
  apply BitVec.eq_of_toNat_eq
  have le : (0x1000000#64) ≤ word := by
    rw [BitVec.le_def]
    exact enough
  change (word - 0x1000000#64).toNat = _
  rw [BitVec.toNat_sub_of_le le, BitVec.toNat_ofNat]
  rw [show 16777216 % 2^64 = 2^24 from rfl, BitVec.toNat_ofNat]
  have bound := word.isLt
  symm
  apply Nat.mod_eq_of_lt
  omega

/-- Unsigned subtract-with-underflow selection implements natural subtraction. -/
theorem saturating_sub (a b : BitVec 64) :
    (if b ≤ a then a - b else 0).toNat = a.toNat - b.toNat := by
  by_cases h : b ≤ a
  · rw [if_pos h, BitVec.toNat_sub_of_le h]
  · simp only [if_neg h]
    rw [BitVec.le_def] at h
    change 0 = a.toNat - b.toNat
    omega

end Quic.RecordGone
