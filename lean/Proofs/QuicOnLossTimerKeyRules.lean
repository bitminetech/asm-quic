import Proofs.QuicOnLossTimerPeriodReport

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address)
open Quic.SetLossTimer (Space latest deadline unset)

theorem keyMask1 (flags : Address) : (flags &&& 2#64) = 0#64 ↔ flags.getLsbD 1 = false := by
  have mask (i : Nat) (h : i < 64) : (2#64).getLsbD i = decide (1 = i) := by
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && (2^1 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow]
    simp [h]
  constructor
  · intro clear
    have bit := congrArg (fun v : Address => v.getLsbD 1) clear
    simpa using bit
  · intro clear
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases h : 1 = i
    · subst i
      simpa using clear
    · simp [h]


theorem keyMask2 (flags : Address) : (flags &&& 4#64) = 0#64 ↔ flags.getLsbD 2 = false := by
  have mask (i : Nat) (h : i < 64) : (4#64).getLsbD i = decide (2 = i) := by
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && (2^2 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow]
    simp [h]
  constructor
  · intro clear
    have bit := congrArg (fun v : Address => v.getLsbD 2) clear
    simpa using bit
  · intro clear
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases h : 2 = i
    · subst i
      simpa using clear
    · simp [h]



theorem antiFlags (v : Address) :
    antiDeadlock v =
      if v &&& 2#64 = 0#64 then .initial
      else if v &&& 4#64 ≠ 0#64 then .initial else .handshake := by
  simp only [antiDeadlock,ne_eq,keyMask1,keyMask2]
  cases v.getLsbD 1 <;> cases v.getLsbD 2 <;> decide

theorem neverSpace (q : Space) : q.id ≠ unset := by
  cases q <;> decide

end Quic.OnLossTimer.Registered
