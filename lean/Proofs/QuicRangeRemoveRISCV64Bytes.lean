import Expected.QuicRangeRemoveRISCV64Bytes
import Proofs.QuicRangeRemoveRISCV64Call
import Proofs.QuicRangeRemoveReference
import Std.Tactic.BVDecide

noncomputable section
namespace Quic.RangeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem store_bytes (s : RAMMachine) (p : Nat) (v : Address) (fits : p+8 ≤ 2^64) :
    bytes (patchWord s (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+8 then UInt8.ofBitVec ((v >>> (8*(q-p))).setWidth 8) else bytes s q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+8
  · have k : q-p < 8 := by omega
    have addr : (BitVec.ofNat 64 p + BitVec.ofNat 64 (q-p)).toNat = q := by
      rw [← BitVec.ofNat_add, show p+(q-p) = q by omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have byte := patchWord_byte s (BitVec.ofNat 64 p) v (q-p) k
    rw [addr] at byte
    simp only [if_pos written, bytes, byte, Option.getD_some]
  · rw [if_neg written]
    unfold bytes
    rw [patchWord_outside]
    intro j hj eq
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p+j < 2^64 by omega)] at eq
    exact written ⟨by omega, by omega⟩

private theorem extractMapped (m : LinuxMapping) (a : Address) (k : Nat) (small : k < 8) :
    (mappedBytes m a 8).extractLsb' (8*k) 8 = m.byteAt (a + BitVec.ofNat 64 k) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k <;>
    simp only [mappedBytes, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  all_goals
    generalize m.byteAt a = b0
    generalize m.byteAt (a + 1#64) = b1
    generalize m.byteAt (a + 2#64) = b2
    generalize m.byteAt (a + 3#64) = b3
    generalize m.byteAt (a + 4#64) = b4
    generalize m.byteAt (a + 5#64) = b5
    generalize m.byteAt (a + 6#64) = b6
    generalize m.byteAt (a + 7#64) = b7
    bv_decide

private theorem offsetPhys (c : RunContext) (lin : LinearState c) (off : Nat) (bound : off < spaceSize) :
    c.physical (c.space + BitVec.ofNat 64 off) = BitVec.ofNat 64 (physicalSpace c+off) := by
  rw [lin.contiguous off bound, BitVec.ofNat_add]
  rw [show BitVec.ofNat 64 (physicalSpace c) = c.physical c.space from BitVec.ofNat_toNat 64 _]

private theorem word_byte (c : RunContext) (lin : LinearState c) (s : RAMMachine) (off k : Nat)
    (kByte : k < 8) (valid : off+k < spaceSize) :
    UInt8.ofBitVec ((wordAt c s (c.space + BitVec.ofNat 64 off) >>> (8*k)).setWidth 8) =
      bytes s (physicalSpace c+off+k) := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  unfold wordAt
  rw [extractMapped _ _ _ kByte, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold RunContext.map mapping bytes
  dsimp only
  have addr := offsetPhys c lin (off+k) valid
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := lin.physicalFits; omega), Nat.add_assoc]

private theorem slotAddr_offset (space : Address) (i : Nat) :
    slotAddr space i = space + BitVec.ofNat 64 (80 + 16 * i) := by
  unfold slotAddr
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem copyState_bytes (c : RunContext) (lin : LinearState c) (s : RAMMachine) (i : Nat)
    (bound : i+1 < 12) :
    bytes (copyState c s i) = copySlot (bytes s) (physicalSpace c) i := by
  let k := 80 + 16 * i
  let p := physicalSpace c + k
  have fit : p+32 ≤ 2^64 := by
    have range := lin.physicalFits
    unfold spaceSize at range
    dsimp [p,k]
    omega
  have source : 80 + 16 * (i+1) = k+16 := by dsimp [k]; omega
  have highDst : c.space + BitVec.ofNat 64 k + 8 = c.space + BitVec.ofNat 64 (k+8) := by
    change c.space + BitVec.ofNat 64 k + BitVec.ofNat 64 8 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have highSrc : c.space + BitVec.ofNat 64 (k+16) + 8 = c.space + BitVec.ofNat 64 (k+16+8) := by
    change c.space + BitVec.ofNat 64 (k+16) + BitVec.ofNat 64 8 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have loFits : k < spaceSize := by unfold spaceSize; dsimp [k]; omega
  have hiFits : k+8 < spaceSize := by unfold spaceSize; dsimp [k]; omega
  unfold copyState iterationSource
  rw [slotAddr_offset, slotAddr_offset, source]
  change bytes (patchWord (patchWord s (c.physical (c.space + BitVec.ofNat 64 k))
    (wordAt c s (c.space + BitVec.ofNat 64 (k+16))))
    (c.physical (c.space + BitVec.ofNat 64 k + 8))
    (wordAt c s (c.space + BitVec.ofNat 64 (k+16) + 8))) = _
  rw [highDst, highSrc, offsetPhys c lin k loFits, offsetPhys c lin (k+8) hiFits]
  rw [show physicalSpace c+(k+8) = p+8 by dsimp [p]; omega, store_bytes _ _ _ (by omega),
    store_bytes _ _ _ (by omega)]
  funext q
  change (if p+8 ≤ q ∧ q < p+8+8 then
      UInt8.ofBitVec ((wordAt c s (c.space + BitVec.ofNat 64 (k+16+8)) >>> (8*(q-(p+8)))).setWidth 8)
    else if p ≤ q ∧ q < p+8 then
      UInt8.ofBitVec ((wordAt c s (c.space + BitVec.ofNat 64 (k+16)) >>> (8*(q-p))).setWidth 8)
    else bytes s q) = _
  have begin : slotAddress (physicalSpace c) i = p := by simp [slotAddress, p, k, Nat.add_assoc]
  have endSlot : slotAddress (physicalSpace c) (i+1) = p+16 := by
    unfold slotAddress p k
    omega
  unfold copySlot
  rw [begin, endSlot]
  by_cases hi : p+8 ≤ q ∧ q < p+8+8
  · rw [if_pos hi, if_pos (show p ≤ q ∧ q < p+16 by omega),
      word_byte c lin _ _ _ (by omega) (by unfold spaceSize; dsimp [p,k] at *; omega)]
    congr 1
    dsimp [p]
    omega
  · rw [if_neg hi]
    by_cases lo : p ≤ q ∧ q < p+8
    · rw [if_pos lo, if_pos (show p ≤ q ∧ q < p+16 by omega),
        word_byte c lin _ _ _ (by omega) (by unfold spaceSize; dsimp [p,k] at *; omega)]
      congr 1
      dsimp [p]
      omega
    · rw [if_neg lo, if_neg (show ¬ (p ≤ q ∧ q < p+16) by omega)]

private theorem copyLoop_bytes (c : RunContext) (lin : LinearState c) (s : RAMMachine) (i fuel : Nat)
    (bound : i+fuel < 12) :
    bytes (copyLoop c s i fuel) = copySlots (physicalSpace c) i (bytes s) fuel := by
  induction fuel generalizing s i with
  | zero => rfl
  | succ fuel ih =>
    have unfoldCopy : copyLoop c s i (fuel+1) = copyLoop c (copyState c s i) (i+1) fuel := by
      unfold copyLoop
      rfl
    rw [unfoldCopy, copySlots, ih _ _ (by omega), copyState_bytes _ lin _ _ (by omega)]

private theorem littleByte (v : Address) (k : Nat) :
    UInt8.ofBitVec ((v >>> (8*k)).setWidth 8) = UInt8.ofNat (v.toNat / 256^k) := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  change UInt8.ofBitVec _ = UInt8.ofBitVec (BitVec.ofNat 8 _)
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem byte_bridge : BytesExpected := by
  intro c lin
  let n := (count c).toNat
  let i := (index c).toNat
  let space := physicalSpace c
  by_cases ok : n ≤ 12 ∧ i < n
  · have arithmetic : (count c - 1).toNat = n - 1 := by
      simp only [BitVec.toNat_sub]
      change (2^64 - 1 + n) % 2^64 = n - 1
      omega
    have countAddress : c.physical (c.space + 72) = BitVec.ofNat 64 (space + countOffset) :=
      offsetPhys c lin countOffset (by decide)
    have countFits : space + countOffset + 8 ≤ 2^64 := by
      have range := lin.physicalFits
      change space + 496 ≤ 2^64 at range
      unfold countOffset
      omega
    have valid : n ≤ capacity ∧ i < n := ok
    have active : i + (n - 1 - i) < 12 := by omega
    let moved := copyLoop c c.initial i (n - 1 - i)
    have viewMoved : bytes moved = copySlots space i (bytes c.initial) (n - 1 - i) :=
      copyLoop_bytes c lin c.initial i (n - 1 - i) active
    change bytes (if n ≤ 12 ∧ i < n then patchWord moved (c.physical (c.space+72)) (count c - 1)
      else c.initial) = _
    rw [if_pos ok, countAddress, store_bytes _ _ _ countFits]
    funext address
    have reference := (loop_refines_reference (bytes c.initial) space n i).2 address
    rw [← reference]
    unfold remove
    rw [if_pos valid]
    change (if space + countOffset ≤ address ∧ address < space + countOffset+8 then
        UInt8.ofBitVec (((count c - 1) >>> (8*(address-(space+countOffset)))).setWidth 8)
      else bytes moved address) =
      storeCount (copySlots space i (bytes c.initial) (n - 1 - i)) space (n-1) address
    simp only [storeCount, littleByte, arithmetic, viewMoved]
  · have bad : ¬ (n ≤ capacity ∧ i < n) := ok
    funext address
    change bytes (if n ≤ 12 ∧ i < n then _ else c.initial) address =
      memoryAfter (bytes c.initial) space n i address
    rw [if_neg ok]
    simp [memoryAfter, Quic.RangeRemove.status, bad]

end Quic.RangeRemove.RISCV64
