import Proofs.QuicCrxCompactRISCV64Validate

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open Quic.Reference.CrxCompact

def decision (l : Load .linuxRV) (s : Guest) (last : Word) :=
  boundsRoute (baseWord l s) last (takenWord l s)

def willMove (l : Load .linuxRV) (s : Guest) :=
  status (inputState l s) = 0 ∧ (inputState l s).taken ≠ 0

theorem decisionPC (small : (countWord l s).toNat ≤ 4) (pos : 0 < (countWord l s).toNat)
    (hit : checkedEnd l s = some last) :
    (decision l s last).2 =
      if status (inputState l s) = 2 then 300
      else if status (inputState l s) = 1 then 292
      else if (inputState l s).taken = 0 then 308 else 128 := by
  have validIff := validScan small pos
  rw [hit, ← checkedLast small hit] at validIff
  simp only [Option.isSome_some,true_and] at validIff
  have lower := checkedTaken pos hit
  have takenZero : (inputState l s).taken = 0 ↔ takenWord l s = 0 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by
      change (takenWord l s).toNat = 0
      rw [h]
      rfl⟩
  rw [decision, boundsDestination]
  simp only [Nat.not_lt.mpr lower, false_or, takenZero]
  by_cases ok : valid (inputState l s) = true
  · have enough := validIff.mp ok
    simp only [Nat.not_lt.mpr enough, if_false, status, ok, Bool.not_true, Bool.false_eq_true,
      ← checkedLast small hit]
    split <;> simp
  · have large := Nat.lt_of_not_ge (fun fits => ok (validIff.mpr fits))
    simp [large,status,Bool.eq_false_iff.mpr ok]

theorem decisionOutcome (small : (countWord l s).toNat ≤ 4) (pos : 0 < (countWord l s).toNat)
    (hit : checkedEnd l s = some last) :
    let pc := (decision l s last).2
    (willMove l s ∧ pc = 128) ∨
      (¬willMove l s ∧ (pc = 300 ∨ pc = 292 ∨ pc = 308) ∧
        exitCode pc = BitVec.ofNat 64 (status (inputState l s))) := by
  rw [decisionPC small pos hit]
  rcases statusCases (inputState l s) with bad | short | good
  · simp [bad,willMove,exitCode]
  · simp [short,willMove,exitCode]
  · by_cases zero : (inputState l s).taken = 0 <;> simp [good,zero,willMove,exitCode]

theorem unchangedOutput {l : Load .linuxRV} {s : Guest} (skip : ¬willMove l s) :
    result machine l s = (BitVec.ofNat 64 (status (inputState l s)), liveByte s s.machine) := by
  change expected (liveByte s s.machine) (key l s).space (key l s).block = _
  unfold expected
  dsimp only
  by_cases bad : status (inputState l s) ≠ 0
  · have rollback := invalidRollback _ bad
    unfold inputState at rollback bad
    rw [rollback]
    rw [if_pos (Bool.or_eq_true _ _ |>.mpr (.inl (decide_eq_true bad)))]
    rfl
  · have zero : (inputState l s).taken = 0 :=
      Classical.byContradiction (fun h => skip ⟨Classical.byContradiction bad, h⟩)
    have rollback := untakenRollback _ zero
    unfold inputState at rollback zero
    rw [rollback]
    rw [if_pos (Bool.or_eq_true _ _ |>.mpr (.inr (beq_iff_eq.mpr zero)))]
    rfl

end Quic.CrxCompact.RISCV64
