import Proofs.QuicCrxCompactRISCV64Bounds

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open Quic.Reference.CrxCompact

theorem boundsSites (base last taken : Word) :
    (boundsRoute base last taken).1.length ≤ 9 ∧
    ∀ i ∈ (boundsRoute base last taken).1, i ∈ offsets := by
  suffices (boundsRoute base last taken).1.length ≤ 9 ∧
      (boundsRoute base last taken).1.all (fun i => decide (i ∈ offsets)) = true by
    exact ⟨this.1, fun i hi => of_decide_eq_true (List.all_eq_true.mp this.2 i hi)⟩
  simp only [boundsRoute, absoluteRoute, roomRoute, branchRoute]
  repeat' first | split | decide +kernel

theorem boundsSafe (entry : Entered machine l s) (base last taken : Word) :
    ∀ o ∈ (boundsRoute base last taken).1.map (plain l.actualEntry),
      Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  exact idleSafe entry _ ((boundsSites base last taken).2 i hi)

theorem boundsDestination (base last taken : Word) :
    (boundsRoute base last taken).2 =
      if last.toNat < taken.toNat ∨ maxCryptoOffset < base.toNat + last.toNat then 300
      else if capacity < last.toNat then 292 else if taken = 0 then 308 else 128 := by
  have test := absoluteEndCheck base last
  unfold boundsRoute absoluteRoute roomRoute branchRoute capacity
  by_cases low : last.toNat < taken.toNat
  · simp [low]
  simp only [low, if_false, false_or]
  by_cases wrap : (base + last).toNat < base.toNat
  · have exceeds : maxCryptoOffset < base.toNat + last.toNat := by
      apply Nat.lt_of_not_ge
      intro fits
      exact Nat.not_le_of_gt wrap (test.mpr fits).1
    simp only [wrap, exceeds, if_true]
  by_cases top : (base + last) >>> 62 ≠ 0
  · have exceeds : maxCryptoOffset < base.toNat + last.toNat := by
      apply Nat.lt_of_not_ge
      intro fits
      exact top (test.mpr fits).2
    simp only [wrap, exceeds, if_true, if_false, if_pos top]
  have fits := test.mp ⟨Nat.le_of_not_gt wrap, Classical.byContradiction top⟩
  simp only [wrap, top, if_false, Nat.not_lt.mpr fits]
  split <;> rfl

def exitCode (pc : Nat) : Word := if pc = 300 then 2 else if pc = 292 then 1 else 0

def exitTrace (l : Load .linuxRV) (pc : Nat) : List Observation :=
  [plain l.actualEntry pc, plain l.actualEntry (pc + 4)]

theorem runExit (entry : Entered machine l s) (pc : Nat) (c : Cursor l s pc)
    (exit : pc = 300 ∨ pc = 292 ∨ pc = 308) :
    ∃ t, Executes l s (exitTrace l pc) c.cpu t ∧
      machine.complete l (withMachine s t) ∧ machine.abi l s (withMachine s t) ∧
      machine.status (withMachine s t) = exitCode pc ∧ t.mem = c.cpu.mem := by
  rcases exit with rfl | rfl | rfl
  · exact finishStatus c entry 2 (by decide +kernel) (by decide +kernel) rfl rfl
  · exact finishStatus c entry 1 (by decide +kernel) (by decide +kernel) rfl rfl
  · exact finishStatus c entry 0 (by decide +kernel) (by decide +kernel) rfl rfl

theorem exitSafe (entry : Entered machine l s) (pc : Nat)
    (exit : pc = 300 ∨ pc = 292 ∨ pc = 308) :
    ∀ o ∈ exitTrace l pc, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o h
  simp [exitTrace] at h
  rcases h with rfl | rfl <;> apply idleSafe entry <;> rcases exit with rfl | rfl | rfl <;> decide +kernel

end Quic.CrxCompact.RISCV64
