import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64CreditMultiply
import Proofs.QuicSetLossTimerRFCRISCV64Decode
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v : Word) :
    mult_to_bits_half .Signed .Signed v (3 : Word) .Low =
      BitVec.ofNat 64 (3 * v.toNat) := by
  change ((BitVec.ofInt 129 (v.toInt * (3 : Word).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.mul_comm v]
  simp only [BitVec.ofNat_mul]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

private theorem highMul (v : Word) :
    mult_to_bits_half .Unsigned .Unsigned v (3 : Word) .High =
      BitVec.ofNat 64 (3 * v.toNat / 2^64) := by
  change ((BitVec.ofInt 129 ((v.toNat : Int) * 3)).extractLsb' 0 128).extractLsb' 64 64 = _
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb (w' := 0), BitVec.ushiftRight_zero,
    widthOfInt _ 128 129 (by decide)]
  change (BitVec.ofInt 128 ((v.toNat : Int) * (3 : Nat))).extractLsb' 64 64 = _
  rw [← Int.natCast_mul, BitVec.ofInt_natCast, Nat.mul_comm v.toNat 3]
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have bound : 3 * v.toNat < 2 ^ 128 := by have hv := v.isLt; omega
  rw [Nat.mod_eq_of_lt bound]

theorem credit_multiply_equal : CreditMultiplyExpected := by
  intro mapping base rx s high off pc stage atPC atRX atThree aligned feature noLanding mul zmmul granted
  have observed : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = off :=
      Quic.CloseTimer.RISCV64.delta base off (by cases high <;> decide)
    simp only [bind, Option.bind, delta]
    cases high <;> rfl
  have fetched := fetch_from_mapping pc (halfword off) (halfword (off + 2)) atPC aligned feature
    (initialFetchGranules_to_fetchGranules granted)
  rw [if_neg (by cases high <;> decide : isRVC (halfword off) ≠ true)] at fetched
  obtain ⟨low, highExec⟩ := creditDecode s noLanding mul zmmul
  cases high
  · let after := put stage .x7 (lowProduct rx)
    have future : after.regs.get? .nextPC = some (pc + 4) :=
      (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x7)).trans (read_put _ _ _)
    have effect : (execute lowCredit).run stage = .ok (.Retire_Success ()) after := by
      change (execute_MUL (.Regidx 6) (.Regidx 5) (.Regidx 7) ⟨.Low, .Signed, .Signed⟩).run stage = _
      simp only [execute_MUL, run_bind, atRX, atThree, mul_op.signed_rs1, mul_op.signed_rs2,
        mul_op.result_part, run_pure]
      erw [lowMul rx]
      rfl
    exact .next observed (retire_base execute _ lowCredit pc (pc + 4) atPC fetched low effect future) (by keepRegisters) (.done _)
  · let after := put stage .x28 (highProduct rx)
    have future : after.regs.get? .nextPC = some (pc + 4) :=
      (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x28)).trans (read_put _ _ _)
    have effect : (execute highCredit).run stage = .ok (.Retire_Success ()) after := by
      change (execute_MUL (.Regidx 6) (.Regidx 5) (.Regidx 28) ⟨.High, .Unsigned, .Unsigned⟩).run stage = _
      simp only [execute_MUL, run_bind, atRX, atThree, mul_op.signed_rs1, mul_op.signed_rs2,
        mul_op.result_part, run_pure]
      erw [highMul rx]
      rfl
    exact .next observed (retire_base execute _ highCredit pc (pc + 4) atPC fetched highExec effect future) (by keepRegisters) (.done _)

end Quic.SetLossTimer.RFC9002.RISCV64
