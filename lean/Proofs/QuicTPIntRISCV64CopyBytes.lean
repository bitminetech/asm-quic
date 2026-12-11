import Expected.QuicTPIntRISCV64CopyBytes
import Proofs.QuicTPIntRISCV64Copy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 1400000

private theorem byteWordFrame (s : RAMMachine) (v : CopyMaterial) (n : Nat)
    (within : n ≤ copyWords v) (contig : ∀ i < copyWords v, ∀ b : Nat, b < 8 →
      v.physical (8 * i + b) = v.physical (8 * i) + BitVec.ofNat 64 b)
    (data : CopyWordsRepresent v) :
    wordLoopImage s (copyWordData v) n = byteLoopImage s (fullByteData v) (8*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have head : n < copyWords v := by omega
    have bound : n < (copyWordData v).chunks.length := by simpa [copyWordData] using head
    have word : (copyWordData v).chunks[n]! = v.words n := by
      rw [getElem!_pos (copyWordData v).chunks n bound]
      simp [copyWordData]
    rw [wordLoopImage,ih (by omega),word,Nat.mul_succ]
    change patchWord (byteLoopImage s (fullByteData v) (8*n)) (v.physical (8*n)) (v.words n) = _
    have addresses (b : Nat) (hb : b < 8) :
        v.physical (8*n) + BitVec.ofNat 64 b = v.physical (8*n+b) :=
      (contig n head b hb).symm
    have representation := data n head
    simp only [patchWord,show List.range 8 = [0,1,2,3,4,5,6,7] by decide,List.foldl_cons,List.foldl_nil,
      byteLoopImage, fullByteData]
    rw [addresses 0 (by decide),addresses 1 (by decide),addresses 2 (by decide),addresses 3 (by decide),
      addresses 4 (by decide),addresses 5 (by decide),addresses 6 (by decide),addresses 7 (by decide),
      representation 0 (by decide),representation 1 (by decide),representation 2 (by decide),representation 3 (by decide),
      representation 4 (by decide),representation 5 (by decide),representation 6 (by decide),representation 7 (by decide)]
    rfl

private theorem byteTail (s : RAMMachine) (v : CopyMaterial) (n : Nat) (within : n ≤ (copyByteData v).wire.length) :
    byteLoopImage (byteLoopImage s (fullByteData v) (8*copyWords v))
        (copyByteData v) n =
      byteLoopImage s (fullByteData v) (8*copyWords v+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have head : n < (copyByteData v).wire.length := by omega
    have fit : 8*copyWords v+n < v.wire.length := by
      have len : (copyByteData v).wire.length = v.wire.length - 8*copyWords v := by simp [copyByteData]
      omega
    have byte : (copyByteData v).wire[n]! = v.wire[8*copyWords v+n]! := by
      rw [getElem!_pos (copyByteData v).wire n head,getElem!_pos v.wire (8*copyWords v+n) fit]
      simp [copyByteData,List.getElem_drop]
    rw [byteLoopImage,ih (by omega),byte]
    rfl

private theorem image_byte (s : RAMMachine) (v : CopyMaterial) (k n : Nat) (hit : k < n)
    (domain : n ≤ v.wire.length)
    (injective : ∀ i j, i < v.wire.length → j < v.wire.length → v.physical i = v.physical j → i = j) :
    (byteLoopImage s (fullByteData v) n).mem[(v.physical k).toNat]? = some v.wire[k]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [byteLoopImage,fullByteData,patchRAM,Std.ExtHashMap.getElem?_insert,beq_iff_eq]
    by_cases same : n = k
    · subst n
      rw [if_pos rfl]
    · have distinct : (v.physical n).toNat ≠ (v.physical k).toNat := by
        intro eq
        exact same (injective n k (by omega) (by omega) (BitVec.eq_of_toNat_eq eq))
      rw [if_neg distinct]
      exact ih (by omega) (by omega)

theorem copy_bytes_equal : CopyBytesExpected := by
  intro s base stage v e repr
  dsimp only
  have img := (copy_equal s base stage v e).2.2.2.2.2.2
  have wordPrefix :
      (if copyMask v.pointers = 0 then wordLoopImage s (copyWordData v) (copyWords v) else s) =
        byteLoopImage s (fullByteData v) (8*copyWords v) := by
    by_cases h : copyMask v.pointers = 0
    · rw [if_pos h]
      exact byteWordFrame s v _ (Nat.le_refl _) e.contig repr
    · rw [if_neg h]
      simp only [copyWords,if_neg h,Nat.mul_zero,byteLoopImage]
  rw [wordPrefix,byteTail _ _ _ (Nat.le_refl _)] at img
  have n : 8*copyWords v + (copyByteData v).wire.length = v.wire.length := by
    simp only [copyByteData,List.length_drop]
    by_cases h : copyMask v.pointers = 0
    · have le := Nat.mod_add_div v.wire.length 8
      simp only [copyWords,if_pos h]
      omega
    · rw [copyWords,if_neg h,Nat.mul_zero,Nat.zero_add,Nat.sub_zero]
  rw [n] at img
  refine ⟨img,?_⟩
  intro injective i hi
  rw [img]
  exact (image_byte s v i v.wire.length hi (Nat.le_refl _) injective).trans
    (congrArg some (getElem!_pos v.wire i hi))

end Quic.TPInt.RISCV64
