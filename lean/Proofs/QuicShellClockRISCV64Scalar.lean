import Expected.QuicShellClockRISCV64
import Proofs.QuicShellTimeRISCV64Decode

noncomputable section
namespace Quic.ShellTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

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

theorem lowMul (v w : Word) :
    mult_to_bits_half .Signed .Signed v w .Low = v * w := by
  change ((BitVec.ofInt 129 (v.toInt * w.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]


theorem executeMul (s : RAMMachine) (lhs rhs dst : regidx) (a b : Word)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s)
    (t : RAMMachine) (written : (wX_bits dst (a * b)).run s = .ok () t) :
    (execute_MUL rhs lhs dst mulLow).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_MUL, run_bind, left, right, mulLow, run_pure]
  erw [lowMul, written]
  rfl

theorem executeAdd (s : RAMMachine) (lhs rhs dst : regidx) (a b : Word)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s)
    (t : RAMMachine) (written : (wX_bits dst (a + b)).run s = .ok () t) :
    (execute_RTYPE rhs lhs dst .ADD).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_RTYPE, run_bind, run_pure, left, right]
  erw [written]
  rfl


theorem executeSub (s : RAMMachine) (lhs rhs dst : regidx) (a b : Word)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s)
    (t : RAMMachine) (written : (wX_bits dst (a - b)).run s = .ok () t) :
    (execute_RTYPE rhs lhs dst .SUB).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_RTYPE, run_bind, run_pure, left, right]
  erw [written]
  rfl

theorem truncNat (n : Nat) :
    to_bits_truncate (l := 64) (n : Int) = BitVec.ofNat 64 n := by
  change ((BitVec.ofInt 65 n).extractLsb' 0 64) = _
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.ushiftRight_zero,
    widthOfInt _ 64 65 (by decide),BitVec.ofInt_natCast]

theorem executeDIV (s : RAMMachine) (lhs rhs dst : regidx) (a b : Word)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s) (positive : b ≠ 0)
    (t : RAMMachine) (written : (wX_bits dst (a / b)).run s = .ok () t) :
    (execute_DIV rhs lhs dst true).run s = .ok (.Retire_Success ()) t := by
  have nz : (Sail.BitVec.toNatInt b == 0) = false := by
    have h : b.toNat ≠ 0 := fun eq => positive (BitVec.toNat_inj.mp eq)
    simp [Sail.BitVec.toNatInt,Int.ofNat_eq_natCast,h]
  simp only [execute_DIV,run_bind,left,right,run_pure,↓reduceIte,nz,
    Bool.false_eq_true,LeanRV64D.Functions.not,Bool.not_true,Bool.false_and]
  have convert : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt a) (Sail.BitVec.toNatInt b)) = a / b := by
    simp only [Sail.BitVec.toNatInt,Int.ofNat_eq_natCast]
    rw [← Int.ofNat_tdiv,truncNat,← BitVec.toNat_udiv,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  erw [convert,written]
  rfl

theorem executeREM (s : RAMMachine) (lhs rhs dst : regidx) (a b : Word)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s) (positive : b ≠ 0)
    (t : RAMMachine) (written : (wX_bits dst (a % b)).run s = .ok () t) :
    (execute_REM rhs lhs dst true).run s = .ok (.Retire_Success ()) t := by
  have nz : (Sail.BitVec.toNatInt b == 0) = false := by
    have h : b.toNat ≠ 0 := fun eq => positive (BitVec.toNat_inj.mp eq)
    simp [Sail.BitVec.toNatInt,Int.ofNat_eq_natCast,h]
  simp only [execute_REM,run_bind,left,right,run_pure,↓reduceIte,nz,
    Bool.false_eq_true,LeanRV64D.Functions.not,Bool.not_true,Bool.false_and]
  have convert : to_bits_truncate (l := 64)
      (Int.tmod (Sail.BitVec.toNatInt a) (Sail.BitVec.toNatInt b)) = a % b := by
    simp only [Sail.BitVec.toNatInt,Int.ofNat_eq_natCast]
    rw [← Int.ofNat_tmod,truncNat,← BitVec.toNat_umod,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  erw [convert,written]
  rfl

end Quic.ShellTime.RISCV64
