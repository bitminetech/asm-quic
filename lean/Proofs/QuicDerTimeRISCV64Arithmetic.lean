import Proofs.QuicDerTimeRISCV64DayTests
import Proofs.QuicDerTimeRISCV64ClockTests

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Sail.ConcurrencyInterfaceV1.PreSail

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

theorem lowMul (v w : Address) :
    mult_to_bits_half .Signed .Signed v w .Low = v * w := by
  change ((BitVec.ofInt 129 (v.toInt * w.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]


theorem executeMul (s : RAMMachine) (lhs rhs dst : regidx) (a b : Address)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s)
    (t : RAMMachine) (written : (wX_bits dst (a * b)).run s = .ok () t) :
    (execute_MUL rhs lhs dst mulLow).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_MUL, run_bind, left, right, mulLow, run_pure]
  erw [lowMul, written]
  rfl

theorem truncNat (n : Nat) :
    to_bits_truncate (l := 64) (n : Int) = BitVec.ofNat 64 n := by
  change ((BitVec.ofInt 65 n).extractLsb' 0 64) = _
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.ushiftRight_zero,
    widthOfInt _ 64 65 (by decide),BitVec.ofInt_natCast]

theorem executeDIV (s : RAMMachine) (lhs rhs dst : regidx) (a b : Address)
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

theorem executeREM (s : RAMMachine) (lhs rhs dst : regidx) (a b : Address)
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

theorem andi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ANDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v &&& sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem xorReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .XOR).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x ^^^ y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_xor {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .XOR)) :
    let t := regStep load.actualEntry off s dst (x ^^^ y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact xorReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


theorem one_srli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [xregWrite _ dst writes]
  rfl

theorem one_mul {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .MUL (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), mulLow)) :
    let t := regStep load.actualEntry off s dst (x * y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact executeMul _ _ _ _ _ _
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right) _ (xregWrite _ dst writes _)

theorem one_div {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (nz : y ≠ 0) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .DIV (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), true)) :
    let t := regStep load.actualEntry off s dst (x / y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact executeDIV _ _ _ _ _ _
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right) nz _ (xregWrite _ dst writes _)

theorem one_rem {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (nz : y ≠ 0) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .REM (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), true)) :
    let t := regStep load.actualEntry off s dst (x % y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact executeREM _ _ _ _ _ _
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right) nz _ (xregWrite _ dst writes _)

open EthLib.Networking.Libp2p.Tls

theorem ordinary (y : Nat) (m : Address) (lo : 1 ≤ m.toNat)
    (hi : m.toNat ≤ 12) (ne : m ≠ 2#64) :
    ((m ^^^ (m >>> 3)) &&& 1#64) + 30 =
      BitVec.ofNat 64 (monthDays y m.toNat) := by
  have cases : m = 1#64 ∨ m = 3#64 ∨ m = 4#64 ∨ m = 5#64 ∨ m = 6#64 ∨ m = 7#64 ∨ m = 8#64 ∨ m = 9#64 ∨ m = 10#64 ∨ m = 11#64 ∨ m = 12#64 := by bv_omega
  rw [nonFeb y _ lo hi (by bv_omega)]
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.DerTime.RISCV64
