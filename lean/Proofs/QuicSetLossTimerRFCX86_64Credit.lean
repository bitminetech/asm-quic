import Expected.QuicSetLossTimerRFCX86_64Credit
import Proofs.QuicSetLossTimerAmplification

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86

private theorem truncQ (v : Val) : Value.trunc .q v = v := by
  change v &&& (~~~(0#64)) = v
  exact BitVec.and_allOnes

theorem creditBranch : CreditBranchExpected := by
  intro receive transmit
  simp only [Flags.sbbCF, Flags.subCF, Flags.adcResult, Flags.addCF, Flags.addResult,
    Flags.carryVal, Value.mulPair, Value.uval, truncQ, Size.bits, BitVec.toNat_ofNat,
    BitVec.toNat_add, datagramSize]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simp only [show (3 : Val).toNat = 3 by decide, show (1200 : Val).toNat = 1200 by decide,
    show (0 : Val).toNat = 0 by decide, Nat.zero_add, Nat.zero_mod, Nat.mod_mod]
  have creditLimit : receive.toNat * 3 / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt creditLimit]
  have high :
      ((if 2 ^ 64 ≤ transmit.toNat + 1200 then (1 : Val) else 0)).toNat =
        (transmit.toNat + 1200) / 2 ^ 64 := by
    split <;> simp <;> omega
  rw [high]
  have txBound : (transmit.toNat + 1200) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt txBound]
  have comparison := amplificationComparison receive transmit
  unfold amplificationWordComparison datagramSize at comparison
  rw [Nat.mul_comm 3] at comparison
  rcases Nat.lt_trichotomy (receive.toNat * 3 / 2 ^ 64) ((transmit.toNat + 1200) / 2 ^ 64) with h | h | h <;>
    split <;> omega

end Quic.SetLossTimer.RFC9002.X86_64
