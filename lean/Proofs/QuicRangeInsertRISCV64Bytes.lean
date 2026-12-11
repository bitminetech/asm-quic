import Proofs.QuicRangeInsertRISCV64Call
import Proofs.RISCV64WordRAM
import Proofs.QuicRangeInsertReference
import Std.Tactic.BVDecide

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem store_bytes (s : RAMMachine) (p : Nat) (v : Address) (fits : p+8 ≤ 2^64) :
    bytes (patchWord s (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+8 then UInt8.ofBitVec ((v >>> (8*(q - p))).setWidth 8) else bytes s q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+8
  · have k : q - p < 8 := by omega
    have addr : (BitVec.ofNat 64 p + BitVec.ofNat 64 (q - p)).toNat = q := by
      rw [← BitVec.ofNat_add, show p+(q - p) = q by omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have byte := patchWord_byte s (BitVec.ofNat 64 p) v (q - p) k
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
    (bound : i < 12) (positive : 0 < i) :
    bytes (copyState c s i) = copySlot (bytes s) (physicalSpace c) i := by
  let k := 80 + 16 * i
  let p := physicalSpace c + k
  have fit : p+16 ≤ 2^64 := by
    have range := lin.physicalFits
    unfold spaceSize at range
    dsimp [p,k]
    omega
  have highDst : c.space + BitVec.ofNat 64 k + 8 = c.space + BitVec.ofNat 64 (k+8) := by
    change c.space + BitVec.ofNat 64 k + BitVec.ofNat 64 8 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have preceding (d : Nat) (small : d ≤ 16) :
      c.space + BitVec.ofNat 64 k - BitVec.ofNat 64 d = c.space + BitVec.ofNat 64 (k - d) := by
    have equation : k - d + d = k := by dsimp [k]; omega
    have wordEq := congrArg (BitVec.ofNat 64) equation
    rw [BitVec.ofNat_add] at wordEq
    bv_omega
  have loFits : k < spaceSize := by unfold spaceSize; dsimp [k]; omega
  have hiFits : k+8 < spaceSize := by unfold spaceSize; dsimp [k]; omega
  unfold copyState
  rw [slotAddr_offset]
  change bytes (patchWord (patchWord s (c.physical (c.space + BitVec.ofNat 64 k))
    (wordAt c s (c.space + BitVec.ofNat 64 k - 16)))
    (c.physical (c.space + BitVec.ofNat 64 k + 8))
    (wordAt c s (c.space + BitVec.ofNat 64 k - 8))) = _
  change bytes (patchWord (patchWord s (c.physical (c.space + BitVec.ofNat 64 k))
    (wordAt c s (c.space + BitVec.ofNat 64 k - 16#64)))
    (c.physical (c.space + BitVec.ofNat 64 k + 8))
    (wordAt c s (c.space + BitVec.ofNat 64 k - 8#64))) = _
  rw [highDst, preceding 16 (by decide), preceding 8 (by decide), offsetPhys c lin k loFits, offsetPhys c lin (k+8) hiFits]
  rw [show physicalSpace c+(k+8) = p+8 by dsimp [p]; omega, store_bytes _ _ _ (by omega),
    store_bytes _ _ _ (by omega)]
  funext q
  change (if p+8 ≤ q ∧ q < p+8+8 then
      UInt8.ofBitVec ((wordAt c s (c.space + BitVec.ofNat 64 (k - 8)) >>> (8*(q - (p+8)))).setWidth 8)
    else if p ≤ q ∧ q < p+8 then
      UInt8.ofBitVec ((wordAt c s (c.space + BitVec.ofNat 64 (k - 16)) >>> (8*(q - p))).setWidth 8)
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

private theorem littleByte (v : Address) (k : Nat) :
    UInt8.ofBitVec ((v >>> (8*k)).setWidth 8) = UInt8.ofNat (v.toNat / 256^k) := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  change UInt8.ofBitVec _ = UInt8.ofBitVec (BitVec.ofNat 8 _)
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

set_option maxHeartbeats 1200000 in
private theorem copyLoop_bytes (c : RunContext) (lin : LinearState c) (s : RAMMachine) (i fuel : Nat)
    (bound : i < 12) (enough : fuel ≤ i) :
    bytes (copyLoop c s i fuel) = copySlots (physicalSpace c) i (bytes s) fuel := by
  induction fuel generalizing s i with
  | zero => rfl
  | succ fuel ih =>
    rw [copyLoop_succ, copySlots, ih _ _ (by omega) (by omega), copyState_bytes _ lin _ _ bound (by omega)]

private theorem singletonBytes (c : RunContext) (lin : LinearState c) (s : RAMMachine) (i : Nat) (pn : Address)
    (bound : i < 12) :
    bytes (patchWord (patchWord s (c.physical (slotAddr c.space i)) pn)
      (c.physical (slotAddr c.space i + 8)) pn) = storeSingleton (bytes s) (physicalSpace c) i (UInt64.ofBitVec pn) := by
  let k : Nat := 80 + 16 * i
  let p := physicalSpace c + k
  have fit : p + 16 ≤ 2^64 := by
    have range := lin.physicalFits
    change physicalSpace c + 496 ≤ 2^64 at range
    dsimp [p,k]
    omega
  have after : slotAddress (physicalSpace c) (i+1) = p+16 := by simp [p,k,slotAddress]; omega
  have low : c.physical (slotAddr c.space i) = BitVec.ofNat 64 p := by
    rw [slotAddr_offset]
    exact offsetPhys c lin k (by change (80 + 16 * i : Nat) < 496; omega)
  have high : c.physical (slotAddr c.space i + 8) = BitVec.ofNat 64 (p+8) := by
    rw [slotAddr_offset]
    change c.physical (c.space + BitVec.ofNat 64 k + BitVec.ofNat 64 8) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, offsetPhys c lin (k+8)]
    · congr 1
    · change (80 + 16 * i + 8 : Nat) < 496
      omega
  rw [low, high, store_bytes _ _ _ (by omega), store_bytes _ _ _ (by omega)]
  funext q
  unfold storeSingleton
  have start : slotAddress (physicalSpace c) i = p := by simp [p, k, slotAddress, Nat.add_assoc]
  rw [start, after]
  change (if p+8 ≤ q ∧ q < p+8+8 then UInt8.ofBitVec ((pn >>> (8*(q - (p+8)))).setWidth 8)
    else if p ≤ q ∧ q < p+8 then UInt8.ofBitVec ((pn >>> (8*(q - p))).setWidth 8)
    else bytes s q) =
    if p ≤ q ∧ q < p+16 then
      UInt8.ofNat (pn.toNat / 256^((q - p)%8)) else bytes s q
  by_cases hi : p+8 ≤ q ∧ q < p+8+8
  · rw [if_pos hi, if_pos (show p ≤ q ∧ q < p+16 by omega), littleByte, show (q - p)%8 = q - (p+8) by omega]
  · rw [if_neg hi]
    by_cases lo : p ≤ q ∧ q < p+8
    · rw [if_pos lo, if_pos (show p ≤ q ∧ q < p+16 by omega), littleByte, show (q - p)%8 = q - p by omega]
    · rw [if_neg lo, if_neg (show ¬ (p ≤ q ∧ q < p+16) by omega)]

set_option maxHeartbeats 1500000 in
theorem byte_bridge : BytesExpected := by
  intro c lin
  let n := (count c).toNat
  let i := (index c).toNat
  let space := physicalSpace c
  let k := cursorStart c
  let pn := packet c
  by_cases active : n ≤ 12 ∧ i ≤ n ∧ i < 12
  · have cap : k < 12 := by unfold k cursorStart; omega
    have cursorEq : k = min n 11 := rfl
    have arithmetic : (BitVec.ofNat 64 k + 1).toNat = k+1 := by
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)]
    have countAddress : c.physical (c.space + 72) = BitVec.ofNat 64 (space+countOffset) :=
      offsetPhys c lin countOffset (by decide)
    have countFits : space + countOffset + 8 ≤ 2^64 := by
      have fit := lin.physicalFits
      change space + 496 ≤ 2^64 at fit
      unfold countOffset
      omega
    have valid : Quic.RangeInsert.valid n i := ⟨active.1, active.2.1⟩
    have kept : i < capacity := active.2.2
    let moved := copyLoop c c.initial k (k - i)
    let stored := patchWord (patchWord moved (c.physical (slotAddr c.space i)) pn)
      (c.physical (slotAddr c.space i+8)) pn
    have movedView : bytes moved = copySlots space k (bytes c.initial) (k - i) :=
      copyLoop_bytes c lin c.initial k (k - i) cap (Nat.sub_le _ _)
    have storedView : bytes stored = storeSingleton (bytes moved) space i (UInt64.ofBitVec pn) :=
      singletonBytes c lin moved i pn active.2.2
    change bytes (if n ≤ 12 ∧ i ≤ n ∧ i < 12 then patchWord stored (c.physical (c.space+72))
        (BitVec.ofNat 64 k + 1) else c.initial) = _
    rw [if_pos active, countAddress, store_bytes _ _ _ countFits]
    rw [← (loop_refines_reference (bytes c.initial) space n i (UInt64.ofBitVec pn)).2]
    unfold insert
    rw [if_pos valid, if_pos kept]
    change (fun q => if space+countOffset ≤ q ∧ q < space+countOffset+8 then
      UInt8.ofBitVec (((BitVec.ofNat 64 k + 1#64) >>> (8 * (q - (space+countOffset)))).setWidth 8)
      else bytes stored q) =
      storeCount (storeSingleton (copySlots space (min n (capacity - 1)) (bytes c.initial)
        (min n (capacity - 1) - i)) space i (UInt64.ofBitVec pn)) space (min n (capacity - 1)+1)
    have arithmetic' : (BitVec.ofNat 64 k + 1#64).toNat = k + 1 := arithmetic
    simp only [littleByte]
    rw [arithmetic']
    simp only [storedView, movedView, cursorEq, show capacity - 1 = 11 by decide]
    funext q
    unfold storeCount
    rfl
  · have inactive : ¬ (Quic.RangeInsert.valid n i ∧ i < capacity) :=
      fun h => active ⟨h.1.1,h.1.2,h.2⟩
    change bytes (if n ≤ 12 ∧ i ≤ n ∧ i < 12 then _ else c.initial) =
      memoryAfter (bytes c.initial) space n i (UInt64.ofBitVec pn)
    rw [if_neg active]
    funext q
    exact (if_neg inactive).symm

end Quic.RangeInsert.RISCV64
