import Proofs.QuicTlsHashRISCV64Registered
import Proofs.QuicHkdfExtractEncoding
import Proofs.QuicHeapFreeRISCV64Ops
import Expected.QuicInitialInstallRISCV64Entry

noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

theorem addOffset (a : Address) (i j : Nat) :
    offset a i + BitVec.ofNat 64 j = offset a (i+j) := Quic.HkdfExtract.plus a i j

theorem offsetInj {i j : Nat} (hi : i < 2272) (hj : j < 2272)
    (eq : offset a i = offset a j) : i = j := by
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  exact h

def xreg : Nat → Register
  | 2 => .x2
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 8 => .x8
  | 9 => .x9
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | 14 => .x14
  | 15 => .x15
  | 16 => .x16
  | 17 => .x17
  | 18 => .x18
  | 19 => .x19
  | 20 => .x20
  | 21 => .x21
  | 22 => .x22
  | 23 => .x23
  | 24 => .x24
  | 25 => .x25
  | 26 => .x26
  | 27 => .x27
  | 28 => .x28
  | 29 => .x29
  | 30 => .x30
  | 31 => .x31
  | _ => .x1

private theorem xreg_word (n : Nat) : RegisterType (xreg n) = Address := by
  unfold xreg
  split <;> rfl

def word (n : Nat) (v : Address) : RegisterType (xreg n) := cast (xreg_word n).symm v

abbrev r : BitVec 5 → regidx := .Regidx
def ValidReg (n : Nat) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
  n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨
  n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31

set_option linter.unusedSimpArgs false

theorem xregRead (s : RAMMachine) (n : Nat)
    (known : ValidReg n)
    (v : Address) (h : s.regs.get? (xreg n) = some (word n v)) :
    (rX_bits (r (BitVec.ofNat 5 n))).run s = .ok v s := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]; exact run_read _ _ _ h)

theorem xregWrite (s : RAMMachine) (n : Nat)
    (known : ValidReg n)
    (v : Address) :
    (wX_bits (r (BitVec.ofNat 5 n)) v).run s = .ok () (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem addi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ADDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v + sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem addReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .ADD).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x+y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x - y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem orReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .OR).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x ||| y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem andi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ANDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v &&& sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl


theorem ori (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ||| sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

def HasWord (s : RAMMachine) (n : Nat) (v : Address) : Prop :=
  if n = 0 then v = 0 else s.regs.get? (xreg n) = some (word n v)

def stage (s : RAMMachine) (next : Address) := put s .nextPC next
abbrev ReadableReg (n : Nat) := n = 0 ∨ ValidReg n

theorem stage_reads {s : RAMMachine} (next : Address) (n : Nat) (v : Address)
    (known : ReadableReg n) (h : HasWord s n v) :
    (rX_bits (r (BitVec.ofNat 5 n))).run (stage s next) = .ok v (stage s next) := by
  rcases known with rfl | hknown
  · simp only [HasWord] at h
    subst v
    rfl
  · apply xregRead _ _ hknown
    have nonzero : n ≠ 0 := by rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have diff : xreg n ≠ .nextPC := by
      rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa only [HasWord, if_neg nonzero, stage, read_put_other _ _ _ _ diff] using h


theorem valid (n : Nat) (h : n ∈ [1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]) :
    ValidReg n := by simpa [ValidReg] using h

theorem volatileX (n : Nat) : volatile (xreg n) = true := by unfold xreg;split <;> rfl

end Quic.InitialInstall.RISCV64
