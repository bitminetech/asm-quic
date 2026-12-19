import Proofs.QuicOnLossTimerPeriodReport

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address)
open Quic.SetLossTimer (Space latest deadline unset)

theorem confirmation_mask (flags : Address) : (flags &&& 8#64) = 0#64 ↔ flags.getLsbD 3 = false := by
  have mask (i : Nat) (h : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && (2^3 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow]
    simp [h]
  constructor
  · intro clear
    have bit := congrArg (fun v : Address => v.getLsbD 3) clear
    simpa using bit
  · intro clear
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases h : 3 = i
    · subst i
      simpa using clear
    · simp [h]


theorem id_application (q : Space) : q.id = 2 ↔ q = .application := by
  cases q <;> decide

theorem skipBest {f : Space → Address} {q : Space} (best : Option Space) (na : f q = unset) :
    consider f best q = best := by
  unfold consider
  rw [na,if_neg]
  have := ((best.map f).getD unset).isLt
  change ¬ 18446744073709551615 < _
  omega

end Quic.OnLossTimer.Registered
