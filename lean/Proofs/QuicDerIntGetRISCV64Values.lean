import Proofs.QuicDerIntGetRISCV64Core

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

theorem wordNat {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem wordSub {n k : Nat} (h : n < 2^64) (hk : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n-k) := by
  apply BitVec.eq_of_toNat_eq
  have hk' : k < 2^64 := by omega
  have hnk : n-k < 2^64 := by omega
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [wordNat hk', wordNat h]; exact hk)),
    wordNat h, wordNat hk', wordNat hnk]

theorem wordID (v : Address) : v = BitVec.ofNat 64 v.toNat := (BitVec.ofNat_toNat 64 v).symm

theorem inputByte {l s} (j : Nat) (hj : j < (key l s).count) :
    liveByte s s.machine (address (key l s).input j) = (ListByte (key l s).bytes j).toBitVec := by
  have eq := slice_get (liveByte s s.machine) (key l s).input (key l s).count j hj
  have inList : j < (key l s).bytes.length := by
    change j < (slice (liveByte s s.machine) (key l s).input (key l s).count).length
    simpa [slice_length] using hj
  rw [ListByte, List.getElem?_eq_getElem inList, Option.getD_some]
  exact (congrArg UInt8.toBitVec eq).symm

theorem byteWord {l s} (j : Nat) (hj : (key l s).start+j < (key l s).count) :
    (liveByte s s.machine (address (key l s).input ((key l s).start+j))).zeroExtend 64 =
      BitVec.ofNat 64 ((key l s).octet j).toNat := by
  rw [inputByte _ hj]
  exact (BitVec.ofNat_toNat 64 _).symm

theorem branchEq (a b : Address) : branchTest .BEQ a b = decide (a.toNat = b.toNat) := by
  by_cases eq : a = b <;> simp [branchTest, eq, BitVec.toNat_inj]
theorem branchNe (a b : Address) : branchTest .BNE a b = decide (a.toNat ≠ b.toNat) := by
  by_cases eq : a = b <;> simp [branchTest, eq, BitVec.toNat_inj]
theorem branchLt (a b : Address) : branchTest .BLTU a b = decide (a.toNat < b.toNat) := rfl
theorem branchGe (a b : Address) : branchTest .BGEU a b = decide (b.toNat ≤ a.toNat) := rfl

def prefixSites : Path → List Nat
  | .needNext => [0, 4, 8]
  | .needMagnitude => [0, 4, 8, 12, 16, 20]
  | .offset => [0, 4, 8, 12, 16, 20, 24, 28, 32]
  | .short => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44]
  | .tag => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60]
  | .empty => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68]
  | .long => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76]
  | .truncated => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84]
  | .negative => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100]
  | .zero => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112]
  | .unnecessary => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120]
  | .accepted true => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124]
  | .oversized => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 128, 132]
  | .accepted false => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 128, 132]

def prefixEvent (p : Public) (i : Nat) : Access :=
  match i with
  | 0 => readAt p.entry 0 (address p.bounds 16) 8
  | 12 => readAt p.entry 12 (address p.bounds 24) 8
  | 24 => readAt p.entry 24 (address p.bounds 8) 8
  | 28 => readAt p.entry 28 (address p.bounds 0) 8
  | 52 => readAt p.entry 52 (address p.input (p.start+0)) 1
  | 64 => readAt p.entry 64 (address p.input (p.start+1)) 1
  | 92 => readAt p.entry 92 (address p.input (p.start+2)) 1
  | 116 => readAt p.entry 116 (address p.input (p.start+3)) 1
  | _ => event p.entry i

def publishSite : Path → Nat
  | .needNext | .needMagnitude => 236
  | .accepted _ => 136
  | _ => 224

end Quic.DerIntGet.RISCV64
