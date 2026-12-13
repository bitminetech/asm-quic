import Proofs.QuicRecvPNRISCV64InsertRun
import Proofs.QuicRecvPNRISCV64RemoveRun

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Linked (addr)

set_option maxHeartbeats 500000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def assembled (mem : ByteMemory) (p : Nat) : BitVec 64 :=
  (mem (p + 7)).toBitVec ++ (mem (p + 6)).toBitVec ++
    (mem (p + 5)).toBitVec ++ (mem (p + 4)).toBitVec ++ (mem (p + 3)).toBitVec ++
    (mem (p + 2)).toBitVec ++ (mem (p + 1)).toBitVec ++ (mem (p + 0)).toBitVec

private theorem wordStitch (m : LinuxMapping) (a : Address) :
    mappedBytes m a 8 =
      m.byteAt (addr a 7) ++ m.byteAt (addr a 6) ++ m.byteAt (addr a 5) ++ m.byteAt (addr a 4) ++
      m.byteAt (addr a 3) ++ m.byteAt (addr a 2) ++ m.byteAt (addr a 1) ++ m.byteAt (addr a 0) := by
  simp only [mappedBytes, addr, BitVec.add_assoc, BitVec.add_zero,
    show 1#64 + 1#64 = 2#64 by decide,
    show 1#64 + 2#64 = 3#64 by decide,
    show 1#64 + 3#64 = 4#64 by decide,
    show 1#64 + 4#64 = 5#64 by decide,
    show 1#64 + 5#64 = 6#64 by decide,
    show 1#64 + 6#64 = 7#64 by decide,
    show 2#64 + 1#64 = 3#64 by decide,
    show 2#64 + 2#64 = 4#64 by decide,
    show 2#64 + 3#64 = 5#64 by decide,
    show 2#64 + 4#64 = 6#64 by decide,
    show 2#64 + 5#64 = 7#64 by decide,
    show 3#64 + 1#64 = 4#64 by decide,
    show 3#64 + 2#64 = 5#64 by decide,
    show 3#64 + 3#64 = 6#64 by decide,
    show 3#64 + 4#64 = 7#64 by decide,
    show 4#64 + 1#64 = 5#64 by decide,
    show 4#64 + 2#64 = 6#64 by decide,
    show 4#64 + 3#64 = 7#64 by decide,
    show 5#64 + 1#64 = 6#64 by decide,
    show 5#64 + 2#64 = 7#64 by decide,
    show 6#64 + 1#64 = 7#64 by decide]

private theorem assembledNat (mem : ByteMemory) (p : Nat) : readWord mem p = (assembled mem p).toNat := by
  let m : LinuxMapping := ⟨fun a => (mem (p + a.toNat)).toBitVec, fun _ => True, fun _ => True⟩
  have eq : mappedBytes m 0 8 = assembled mem p := by rw [wordStitch]; rfl
  rw [← eq, mappedToNat]
  unfold readWord
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have lane := List.mem_range.mp hi
  change _ = (mem (p + (addr 0 i).toNat)).toBitVec.toNat * 256 ^ i
  have address : (addr (0 : Address) i).toNat = i := by
    change (0#64 + BitVec.ofNat 64 i).toNat = i
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [address, UInt8.toNat_toBitVec]

private theorem assembledByte (mem : ByteMemory) (p k : Nat) (lane : k < 8) :
    (((assembled mem p) >>> (8 * k)).setWidth 8) = (mem (p + k)).toBitVec := by
  have options : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  unfold assembled
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [BitVec.setWidth_ushiftRight_eq_extractLsb, Nat.reduceMul, Nat.reduceSub,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self]

private theorem byteOfWidth (v : BitVec 64) (k : Nat) :
    byteOf v.toNat k = UInt8.ofBitVec ((v >>> (8 * k)).setWidth 8) := by
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat)^k = 2 ^ (8 * k) from (Nat.pow_mul 2 8 k).symm]
  rfl

theorem readWordByte (mem : ByteMemory) (p k : Nat) (lane : k < 8) :
    byteOf (readWord mem p) k = mem (p + k) := by
  rw [assembledNat, byteOfWidth, assembledByte mem p k lane]

theorem copySlotAt (mem : ByteMemory) (space src dst q : Nat) :
    copySlotImage mem space src dst q =
      if slotAddress space dst ≤ q ∧ q < slotAddress space (dst + 1)
      then mem (slotAddress space src + (q - slotAddress space dst))
      else mem q := by
  let base := slotAddress space dst
  let source := slotAddress space src
  change wordStore (wordStore mem base (readWord mem source)) (base + 8) (readWord mem (source + 8)) q = _
  have finish : slotAddress space (dst + 1) = base + 16 := by dsimp [base, slotAddress]; omega
  rw [finish]
  by_cases full : base ≤ q ∧ q < base + 16
  · rw [if_pos full]
    by_cases high : base + 8 ≤ q
    · rw [wordStore, if_pos (by omega), readWordByte _ _ _ (by omega)]
      congr 1
      omega
    · rw [wordStore, if_neg (by omega), wordStore, if_pos (by omega), readWordByte _ _ _ (by omega)]
  · rw [if_neg full, wordStore, if_neg (by omega), wordStore, if_neg (by omega)]

theorem removeCopy (mem : ByteMemory) (space i q : Nat) :
    copySlotImage mem space (i + 1) i q =
      if slotAddress space i ≤ q ∧ q < slotAddress space (i + 1) then mem (q + 16) else mem q := by
  rw [copySlotAt]
  split
  · congr 1
    unfold slotAddress at *
    omega
  · rfl

theorem insertCopy (mem : ByteMemory) (space k q : Nat) (positive : k > 0) :
    copySlotImage mem space (k - 1) k q =
      if slotAddress space k ≤ q ∧ q < slotAddress space (k + 1) then mem (q - 16) else mem q := by
  rw [copySlotAt]
  split
  · congr 1
    unfold slotAddress at *
    omega
  · rfl

theorem removalTailAt (mem : ByteMemory) (space count i fuel q : Nat) :
    removalTailImage space count i fuel mem q =
      if countAt space q then byteOf (count - 1) (q - (space + 72))
      else if slotAddress space i ≤ q ∧ q < slotAddress space (i + fuel) then mem (q + 16)
      else mem q := by
  induction fuel generalizing i mem with
  | zero =>
    simp only [removalTailImage, Nat.add_zero]
    have none : ¬ (slotAddress space i ≤ q ∧ q < slotAddress space i) := by omega
    simp only [if_neg none]
    rfl
  | succ fuel ih =>
    rw [removalTailImage, ih]
    by_cases cnt : countAt space q
    · simp only [if_pos cnt]
    · simp only [if_neg cnt]
      by_cases later : slotAddress space (i + 1) ≤ q ∧ q < slotAddress space (i + 1 + fuel)
      · have all : slotAddress space i ≤ q ∧ q < slotAddress space (i + (fuel + 1)) := by
          unfold slotAddress at *; omega
        rw [if_pos later, if_pos all, removeCopy]
        rw [if_neg (by unfold slotAddress at later ⊢; omega)]
      · rw [if_neg later, removeCopy]
        have eq : (slotAddress space i ≤ q ∧ q < slotAddress space (i + (fuel + 1))) ↔
            (slotAddress space i ≤ q ∧ q < slotAddress space (i + 1)) := by
          unfold slotAddress at later ⊢
          omega
        simp only [eq]

theorem insertionWriteAt (mem : ByteMemory) (space i count packet q : Nat) :
    insertionWrite space i count packet mem q =
      if countAt space q then byteOf count (q - (space + 72))
      else if slotAddress space i ≤ q ∧ q < slotAddress space (i + 1)
        then byteOf packet ((q - slotAddress space i) % 8)
      else mem q := by
  let base := slotAddress space i
  change wordStore (wordStore (wordStore mem base packet) (base + 8) packet) (space + countOffset) count q = _
  have endSlot : slotAddress space (i + 1) = base + 16 := by dsimp [base, slotAddress]; omega
  rw [endSlot, wordStore]
  change (if countAt space q then _ else _) = _
  split
  · rfl
  · by_cases inCell : base ≤ q ∧ q < base + 16
    · rw [if_pos inCell]
      by_cases high : base + 8 ≤ q
      · rw [wordStore, if_pos (by omega), show (q - base) % 8 = q - (base + 8) by omega]
      · rw [wordStore, if_neg (by omega), wordStore, if_pos (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg inCell, wordStore, if_neg (by omega), wordStore, if_neg (by omega)]

theorem insertionTailAt (mem : ByteMemory) (space i count packet k fuel q : Nat) (sized : i + fuel = k) :
    insertionTailImage space i count packet k fuel mem q =
      if countAt space q then byteOf count (q - (space + 72))
      else if slotAddress space i ≤ q ∧ q < slotAddress space (i + 1)
        then byteOf packet ((q - slotAddress space i) % 8)
      else if slotAddress space (i + 1) ≤ q ∧ q < slotAddress space (k + 1) then mem (q - 16)
      else mem q := by
  induction fuel generalizing k mem with
  | zero =>
    have same : k = i := by omega
    subst k
    have none : ¬ (slotAddress space (i + 1) ≤ q ∧ q < slotAddress space (i + 1)) := by omega
    rw [insertionTailImage, insertionWriteAt]
    simp only [if_neg none, Nat.add_zero]
  | succ fuel ih =>
    rw [insertionTailImage, ih _ _ (by omega)]
    by_cases cnt : countAt space q
    · simp only [if_pos cnt]
    · simp only [if_neg cnt]
      by_cases inserted : slotAddress space i ≤ q ∧ q < slotAddress space (i + 1)
      · simp only [if_pos inserted]
      · simp only [if_neg inserted]
        by_cases earlier : slotAddress space (i + 1) ≤ q ∧ q < slotAddress space (k - 1 + 1)
        · have all : slotAddress space (i + 1) ≤ q ∧ q < slotAddress space (k + 1) := by
            unfold slotAddress at *; omega
          rw [if_pos earlier, if_pos all, insertCopy _ _ _ _ (by omega)]
          rw [if_neg (by unfold slotAddress at earlier ⊢; omega)]
        · rw [if_neg earlier, insertCopy _ _ _ _ (by omega)]
          have eq : (slotAddress space (i + 1) ≤ q ∧ q < slotAddress space (k + 1)) ↔
              (slotAddress space k ≤ q ∧ q < slotAddress space (k + 1)) := by
            unfold slotAddress at earlier ⊢
            omega
          simp only [eq]

end Quic.RecvPN.RISCV64
