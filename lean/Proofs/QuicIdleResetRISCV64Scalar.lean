import Proofs.QuicIdleResetRISCV64Jump

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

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

theorem addImmediateStep (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (imm : BitVec 12) (src dst : regidx) (rd : Register)
    (a : Word) (value : RegisterType rd)
    (catalog : words[j]? = some (word,.ITYPE (imm,src,dst,.ADDI)))
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (read : (rX_bits src).run (staged c s j) = .ok a (staged c s j))
    (written : (wX_bits dst (a + imm.signExtend 64)).run (staged c s j) =
      .ok () (put (staged c s j) rd value))
    (noNext : .nextPC ≠ rd) (changed : ¬preserved rd) :
    Fetched s [(address c.base (4 * j),none,none)] (doneReg c s j rd value) ∧
      Frame c (doneReg c s j rd value) := by
  have obs : observe s (.ITYPE (imm,src,dst,.ADDI)) = some (address c.base (4 * j),none,none) := by
    simp [observe,pc]
  exact pureStep c e s frame j word _ rd value catalog pc obs
    (add_immediate imm src dst a read written) noNext changed

theorem multiplyStep (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (lhs rhs dst : regidx) (rd : Register)
    (a b : Word) (value : RegisterType rd)
    (catalog : words[j]? = some (word,.MUL (rhs,lhs,dst,mulLow)))
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (left : (rX_bits lhs).run (staged c s j) = .ok a (staged c s j))
    (right : (rX_bits rhs).run (staged c s j) = .ok b (staged c s j))
    (written : (wX_bits dst (a * b)).run (staged c s j) = .ok () (put (staged c s j) rd value))
    (noNext : .nextPC ≠ rd) (changed : ¬preserved rd) :
    Fetched s [(address c.base (4 * j),none,none)] (doneReg c s j rd value) ∧
      Frame c (doneReg c s j rd value) := by
  have obs : observe s (.MUL (rhs,lhs,dst,mulLow)) = some (address c.base (4 * j),none,none) := by
    simp [observe,pc]
  exact pureStep c e s frame j word _ rd value catalog pc obs
    (executeMul _ lhs rhs dst a b left right _ written) noNext changed

theorem addStep (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (lhs rhs dst : regidx) (rd : Register)
    (a b : Word) (value : RegisterType rd)
    (catalog : words[j]? = some (word,.RTYPE (rhs,lhs,dst,.ADD)))
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (left : (rX_bits lhs).run (staged c s j) = .ok a (staged c s j))
    (right : (rX_bits rhs).run (staged c s j) = .ok b (staged c s j))
    (written : (wX_bits dst (a + b)).run (staged c s j) = .ok () (put (staged c s j) rd value))
    (noNext : .nextPC ≠ rd) (changed : ¬preserved rd) :
    Fetched s [(address c.base (4 * j),none,none)] (doneReg c s j rd value) ∧
      Frame c (doneReg c s j rd value) := by
  have obs : observe s (.RTYPE (rhs,lhs,dst,.ADD)) = some (address c.base (4 * j),none,none) := by
    simp [observe,pc]
  exact pureStep c e s frame j word _ rd value catalog pc obs
    (executeAdd _ lhs rhs dst a b left right _ written) noNext changed

end Quic.IdleReset.RISCV64
