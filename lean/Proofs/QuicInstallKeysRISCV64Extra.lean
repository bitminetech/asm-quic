import Proofs.QuicInstallKeysRISCV64Push
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Quic.HeapFree.RISCV64 (Condition branch_effect jump)
variable {off n k j dest src : Nat} {v x y d : Address}

theorem At.branch (h : At p base s t off) (e : Entry p base s perm)
    (r : HasWord t k x) (kr : ReadableReg k) (r2 : HasWord t j y) (kr2 : ReadableReg j) (cond : Condition) (imm : BitVec 13)
    (site : Certified off n (.BTYPE (imm,rx j,rx k,cond.op)))
    (dst : offset base off + sign_extend (m:=64) imm = offset base dest)
    (even : dest % 2 = 0) :
    let u := if cond.holds x y then jumped t (offset base (off+n)) (offset base dest)
      else skipped t (offset base (off+n))
    Path base t [observe (offset base off) off t] u ∧
      At p base s u (if cond.holds x y then dest else off+n) := by
  have f := stageFrame h (offset base (off+n))
  have br := branch_effect _ _ _ x y imm (rx k) (rx j) cond (stagePC h (offset base (off+n)))
    (stage_reads _ k _ kr r) (stage_reads _ j _ kr2 r2) dst (aligned e even) (e.controls _ f).1
  by_cases take : cond.holds x y
  · simp only [take,if_true] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,
      frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩
  · simp only [take,if_false] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,frame_put f .PC _ rfl⟩


theorem ori (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ||| sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl


theorem At.ori (h : At p base s t off) (e : Entry p base s perm)
    (read : HasWord t src v) (known : ValidReg src) (imm : BitVec 12)
    (site : Certified off n (.ITYPE (imm, rx src, rx src, .ORI))) :
    let u := set t (offset base (off+n)) src (v ||| sign_extend (m:=64) imm)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  apply h.setReg e site
  exact RISCV64.ori _ _ _ _ _ known (stage_reads _ _ _ (.inr known) read)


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

private theorem lowMul (v w : Address) :
    mult_to_bits_half .Signed .Signed v w .Low = v * w := by
  change ((BitVec.ofInt 129 (v.toInt * w.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem multiplyLowEffect {s after : RAMMachine} (lhs rhs dst : regidx) (index step : Address)
    (cursor : (rX_bits lhs).run s = .ok index s)
    (stride : (rX_bits rhs).run s = .ok step s)
    (written : (wX_bits dst (index * step)).run s = .ok () after) :
    (execute_MUL rhs lhs dst { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, cursor, stride, run_pure]
  erw [lowMul, written]
  rfl


theorem At.multiply (h : At p base s t 32) (e : Entry p base s perm)
    (left : HasWord t 10 x) (right : HasWord t 5 y) :
    let u := set t (offset base 36) 19 (x * y)
    Path base t [observe (offset base 32) 32 t] u ∧ At p base s u 36 := by
  apply h.setReg e site32
  exact multiplyLowEffect _ _ _ x y
    (stage_reads _ 10 _ (.inr (valid 10 (by decide))) left)
    (stage_reads _ 5 _ (.inr (valid 5 (by decide))) right)
    (xregWrite _ 19 (valid 19 (by decide)) _)

theorem At.move {off src : Nat} {v : Address} (h : At p base s t off)
    (e : Entry p base s perm) (read : HasWord t src v) (known : ValidReg src)
    (dst : Nat) (write : ValidReg dst) (site : Certified off 2 (.RTYPE (rx src,rx 0,rx dst,.ADD))) :
    let u := set t (offset base (off+2)) dst v
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+2) := by
  have path := h.addReg e (zero t) read (.inl rfl) (.inr known) dst write site
  rw [show (0 : Address) + v = v from BitVec.zero_add _] at path
  exact path



end Quic.InstallKeys.RISCV64
