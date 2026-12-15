import Reference.QuicStreamDrop

namespace Quic.StreamDrop

theorem bitEight (v : BitVec 64) : (v &&& 256 = 0) ↔ v.getLsbD 8 = false := by
  constructor
  · intro eq
    have atBit := congrArg (fun w : BitVec 64 => w.getLsbD 8) eq
    simpa using atBit
  · intro zero
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have mask : (256 : BitVec 64).getLsbD i = decide (i = 8) := by
      change (BitVec.ofNat 64 (2^8)).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      by_cases h : i = 8 <;> simp [h, Ne.symm]
    rw [BitVec.getLsbD_and, mask]
    by_cases h : i = 8
    · subst i; simpa using zero
    · simp [h]

end Quic.StreamDrop
