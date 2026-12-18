import Proofs.QuicPeerStreamRequest

namespace Quic.PeerStream.Registered

theorem bitOne (v : BitVec 64) : (v &&& 2 = 0) ↔ v.getLsbD 1 = false := by
  constructor
  · intro eq
    have atBit := congrArg (fun w : BitVec 64 => w.getLsbD 1) eq
    simpa using atBit
  · intro zero
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have mask : (2 : BitVec 64).getLsbD i = decide (i = 1) := by
      change (BitVec.ofNat 64 (2^1)).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      by_cases h : i = 1 <;> simp [h, Ne.symm]
    rw [BitVec.getLsbD_and, mask]
    by_cases h : i = 1
    · subst i; simpa using zero
    · simp [h]


theorem direction (n : Nat) :
    (BitVec.ofNat 64 n).getLsbD 1 = decide (2 ≤ n % 4) := by
  rw [BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq]
  simp [Nat.pow_one]
  omega

theorem directionMask (n : Nat) : ((BitVec.ofNat 64 n) &&& 2 ≠ 0) ↔ 2 ≤ n % 4 := by
  rw [Ne,bitOne,direction]
  simp

end Quic.PeerStream.Registered
