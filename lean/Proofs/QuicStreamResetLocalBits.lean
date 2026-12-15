import Proofs.QuicStreamDropBitEight
import Reference.QuicStreamResetLocal

namespace Quic.StreamResetLocal

theorem bitEleven (v : BitVec 64) : (v &&& 2048 = 0) ↔ v.getLsbD 11 = false := by
  constructor
  · intro eq
    have atBit := congrArg (fun w : BitVec 64 => w.getLsbD 11) eq
    simpa using atBit
  · intro zero
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have mask : (2048 : BitVec 64).getLsbD i = decide (i = 11) := by
      change (BitVec.ofNat 64 (2^11)).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      by_cases h : i = 11 <;> simp [h, Ne.symm]
    rw [BitVec.getLsbD_and, mask]
    by_cases h : i = 11
    · subst i; simpa using zero
    · simp [h]

theorem baseBit (f : BitVec 64) : (f ||| 18944).getLsbD 8 = f.getLsbD 8 := by simp

theorem resetMask (f : BitVec 64) :
    (if f.getLsbD 8 then f ||| 18944 else (f ||| 18944) ||| 1280) &&& (-13) = resetFlags f := by
  rfl

end Quic.StreamResetLocal
