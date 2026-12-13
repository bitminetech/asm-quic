import Proofs.QuicCrxCompactX86Scalar
import Proofs.QuicCrxCompactReference

namespace Quic.CrxCompact.X86_64

open X86

set_option maxHeartbeats 1000000

theorem addCarry (a b : Word) (f : Flags) :
    Cc.eval .b (Flags.add .q a b f) = decide (2^64 ≤ a.toNat + b.toNat) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval, Flags.add, Flags.addCF, Value.uval, Value.trunc, Size.mask, mask]

theorem absoluteEndBranch (a b : Word) :
    (2^64 ≤ a.toNat + b.toNat ∨ (a+b) >>> (62 : Nat) ≠ 0#64) ↔
      Quic.Reference.CrxCompact.maxCryptoOffset < a.toNat + b.toNat := by
  by_cases overflow : 2^64 ≤ a.toNat + b.toNat
  · have outOfRange : Quic.Reference.CrxCompact.maxCryptoOffset < a.toNat + b.toNat := by
      unfold Quic.Reference.CrxCompact.maxCryptoOffset
      omega
    simp [overflow, outOfRange]
  · have notWrap : a.toNat ≤ (a+b).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_not_ge overflow)]
      omega
    have good := absoluteEndCheck a b
    rw [and_iff_right notWrap] at good
    simpa [overflow, Nat.not_le] using not_congr good

end Quic.CrxCompact.X86_64
