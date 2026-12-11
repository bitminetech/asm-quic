import Expected.QuicRangesRemoveRISCV64Bytes
import Proofs.QuicRangesRemoveRISCV64Call
import Proofs.QuicRangesRemoveReference
import Std.Tactic.BVDecide

noncomputable section
namespace Quic.RangesRemove.RISCV64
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

private theorem offsetPhys (c : RunContext) (lin : LinearState c) (off : Nat) (bound : off < listSize (capacity c).toNat) :
    c.physical (c.space + BitVec.ofNat 64 off) = BitVec.ofNat 64 (physicalSpace c+off) := by
  rw [lin.contiguous off bound, BitVec.ofNat_add]
  rw [show BitVec.ofNat 64 (physicalSpace c) = c.physical c.space from BitVec.ofNat_toNat 64 _]

private theorem word_byte (c : RunContext) (lin : LinearState c) (s : RAMMachine) (off k : Nat)
    (kByte : k < 8) (valid : off+k < listSize (capacity c).toNat) :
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
    slotAddr space i = space + BitVec.ofNat 64 (8 + 16 * i) := by
  unfold slotAddr
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem copyState_bytes (c : RunContext) (lin : LinearState c) (s : RAMMachine) (i : Nat)
    (bound : i+1 < (capacity c).toNat) :
    bytes (copyState c s i) = copySlot (bytes s) (physicalSpace c) i := by
  let k := 8 + 16 * i
  let p := physicalSpace c + k
  have fit : p+32 ≤ 2^64 := by
    have range := lin.physicalFits
    unfold listSize at range
    dsimp [p,k]
    omega
  have source : 8 + 16 * (i+1) = k+16 := by dsimp [k]; omega
  have highDst : c.space + BitVec.ofNat 64 k + 8 = c.space + BitVec.ofNat 64 (k+8) := by
    change c.space + BitVec.ofNat 64 k + BitVec.ofNat 64 8 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have highSrc : c.space + BitVec.ofNat 64 (k+16) + 8 = c.space + BitVec.ofNat 64 (k+16+8) := by
    change c.space + BitVec.ofNat 64 (k+16) + BitVec.ofNat 64 8 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have loFits : k < listSize (capacity c).toNat := by unfold listSize; dsimp [k]; omega
  have hiFits : k+8 < listSize (capacity c).toNat := by unfold listSize; dsimp [k]; omega
  unfold copyState iterationSource
  rw [slotAddr_offset, slotAddr_offset, source]
  dsimp only
  rw [highDst, highSrc, offsetPhys c lin k loFits, offsetPhys c lin (k+8) hiFits]
  let low := wordAt c s (c.space + BitVec.ofNat 64 (k+16))
  let intermediate := patchWord s (BitVec.ofNat 64 p) low
  let high := wordAt c intermediate (c.space + BitVec.ofNat 64 (k+16+8))
  change bytes (patchWord intermediate (BitVec.ofNat 64 (physicalSpace c+(k+8))) high) = _
  rw [show physicalSpace c+(k+8) = p+8 by dsimp [p]; omega, store_bytes _ _ _ (by omega)]
  have lower := store_bytes s p low (by omega)
  change bytes intermediate = _ at lower
  rw [lower]
  funext q
  change (if p+8 ≤ q ∧ q < p+8+8 then
      UInt8.ofBitVec ((high >>> (8*(q-(p+8)))).setWidth 8)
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
  · unfold high
    rw [if_pos hi, if_pos (show p ≤ q ∧ q < p+16 by omega),
      word_byte c lin _ _ _ (by omega) (by unfold listSize; dsimp [p,k] at *; omega)]
    rw [lower]
    have separate : ¬ (p ≤ physicalSpace c + (k+16+8) + (q-(p+8)) ∧
        physicalSpace c + (k+16+8) + (q-(p+8)) < p+8) := by dsimp [p]; omega
    dsimp only
    rw [if_neg separate]
    congr 1
    dsimp [p]
    omega
  · rw [if_neg hi]
    by_cases lo : p ≤ q ∧ q < p+8
    · rw [if_pos lo, if_pos (show p ≤ q ∧ q < p+16 by omega),
        word_byte c lin _ _ _ (by omega) (by unfold listSize; dsimp [p,k] at *; omega)]
      congr 1
      dsimp [p]
      omega
    · rw [if_neg lo, if_neg (show ¬ (p ≤ q ∧ q < p+16) by omega)]

private theorem copyLoop_bytes (c : RunContext) (lin : LinearState c) (s : RAMMachine) (i fuel : Nat)
    (bound : i+fuel < (capacity c).toNat) :
    bytes (copyLoop c s i fuel) = copySlots (physicalSpace c) i (bytes s) fuel := by
  induction fuel generalizing s i with
  | zero => rfl
  | succ fuel ih =>
    have unfoldCopy : copyLoop c s i (fuel+1) = copyLoop c (copyState c s i) (i+1) fuel := by
      unfold copyLoop
      rfl
    rw [unfoldCopy, copySlots, ih _ _ (by omega), copyState_bytes _ lin _ _ (by omega)]

theorem count_input (c : RunContext) :
    (count c).toNat = Quic.RangesRemove.count (bytes c.initial) (physicalSpace c) := by
  change ((mappedBytes (c.map c.initial) c.space 1).zeroExtend 64).toNat = _
  simp [mappedBytes, RunContext.map, mapping, physicalSpace, Quic.RangesRemove.count, bytes]
  have h := BitVec.isLt ((c.initial.mem[(c.physical c.space).toNat]?).getD 0)
  omega

private theorem store_byte (s : RAMMachine) (p : Address) (v : BitVec 8) :
    bytes (patchRAM s p v) =
      fun address => if address = p.toNat then UInt8.ofBitVec v else bytes s address := by
  funext address
  by_cases h : address = p.toNat
  · subst address
    simp [bytes, patchRAM_at]
  · simp [h, bytes, patchRAM_outside _ _ _ _ h]

theorem byte_bridge : BytesExpected := by
  intro c lin
  let n := (count c).toNat
  let i := (index c).toNat
  let cap := (capacity c).toNat
  let space := physicalSpace c
  have input : Quic.RangesRemove.count (bytes c.initial) space = n := (count_input c).symm
  have reference := (loop_refines_reference (bytes c.initial) space i cap).2
  funext address
  rw [← reference address]
  unfold remove
  rw [input]
  by_cases ok : n ≤ cap ∧ i < n
  · rw [if_pos ok]
    let moved := copyLoop c c.initial i (n - 1 - i)
    have viewMoved : bytes moved = copySlots space i (bytes c.initial) (n - 1 - i) :=
      copyLoop_bytes c lin c.initial i (n - 1 - i) (by omega)
    have arithmetic : (count c - 1).toNat = n - 1 := by
      simp only [BitVec.toNat_sub]
      change (2^64 - 1 + n) % 2^64 = n - 1
      have finite := BitVec.isLt (count c)
      change n < 2^64 at finite
      omega
    have countByte : UInt8.ofBitVec ((count c - 1).truncate 8) = UInt8.ofNat (n - 1) := by
      change UInt8.ofBitVec _ = UInt8.ofBitVec (BitVec.ofNat 8 _)
      rw [← arithmetic]
      congr 1
    unfold callRAM
    rw [if_pos ok, store_byte, ← show space = (c.physical c.space).toNat from rfl, countByte, viewMoved]
    rfl
  · rw [if_neg ok]
    unfold callRAM
    rw [if_neg ok]

end Quic.RangesRemove.RISCV64
