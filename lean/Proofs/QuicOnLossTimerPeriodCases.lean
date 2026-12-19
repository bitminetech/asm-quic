import Proofs.QuicOnLossTimerPeriodReport

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address)
open Quic.SetLossTimer (Space latest deadline unset)

theorem periodCases (p : Buffers) (m : HeapAlloc.Bytes) (q : Space) :
    let r := (timers p m).recovery
    let y := PTOPeriodUncapped.result (periodWords p m q.id)
    y = (0,some (narrowedPeriod r q)) ∨ y = (2,none) ∧ narrowedPeriod r q = unset := by
  dsimp only [periodWords,PTOPeriodUncapped.result,narrowedPeriod,PTOPeriodUncapped.period]
  split <;> simp

theorem deadlineSum (v w : Address) :
    (if (v+w).toNat < w.toNat ∨ v+w = unset then latest else v+w) =
      deadline v w.toNat := by
  have top : latest.toNat = 2^64-2 := rfl
  have never : unset.toNat = 2^64-1 := rfl
  apply BitVec.eq_of_toNat_eq
  unfold deadline
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  split <;> simp only [BitVec.toNat_add,← BitVec.toNat_inj] at * <;> omega

theorem deadlineCarry (v w : Address) :
    (if 2^64 ≤ v.toNat + w.toNat ∨ v+w = unset then latest else v+w) =
      deadline v w.toNat := by
  rw [← deadlineSum]
  have eq : 2^64 ≤ v.toNat + w.toNat ↔ (v+w).toNat < w.toNat := by
    rw [BitVec.toNat_add];omega
  simp only [eq]

end Quic.OnLossTimer.Registered
