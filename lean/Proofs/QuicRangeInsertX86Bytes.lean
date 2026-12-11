import Expected.QuicRangeInsertX86Call
import Proofs.QuicRangeInsertReference
import Proofs.QuicRangeInsertX86Iteration
import Std.Tactic.BVDecide

namespace Quic.RangeInsert.X86_64
open X86

private theorem read_write64_other (m : Mem) (p q v : Val)
    (outside : ∀ k : Nat, k < 8 → q ≠ p + BitVec.ofNat 64 k) :
    (m.writeSize .q p v).read q = m.read q :=
  writeN_other m p q v 8 outside

private theorem read_write64_same (m : Mem) (p v : Val) (k : Nat) (lt : k < 8) :
    (m.writeSize .q p v).read (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k
  all_goals
    simp only [Mem.writeSize, Size.bytes, Mem.writeN, BitVec.add_assoc, BitVec.add_zero,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    simp (disch := bv_omega) only [Mem.read_write_same, Mem.read_write_ne]
    first | rfl | simp only [← BitVec.shiftRight_add, Nat.reduceAdd, BitVec.setWidth_ushiftRight_eq_extractLsb]

private theorem extract_read_low (v : Val) (b : BitVec 8) :
    ((v <<< 8) ||| b.setWidth 64).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega]

private theorem extract_read_next (v : Val) (b : BitVec 8) (k : Nat) (hk : k < 7) :
    ((v <<< 8) ||| b.setWidth 64).extractLsb' (8*(k+1)) 8 = v.extractLsb' (8*k) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have index : 8*(k+1)+i-8 = 8*k+i := by omega
  have outside : b.getLsbD (8*(k+1)+i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp [hi, show 8*(k+1)+i < 64 by omega, show ¬ (8*(k+1)+i < 8) by omega, index, outside]
  exact (BitVec.getLsbD_eq_getElem (by omega)).symm

private theorem extract_readN (m : Mem) (p : Val) (n k : Nat) (kn : k < n) (k8 : k < 8) :
    (m.readN p n).extractLsb' (8*k) 8 = m.read (p + BitVec.ofNat 64 k) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simpa only [Mem.readN, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        using extract_read_low (m.readN (p+1) n) (m.read p)
    | succ k =>
      rw [Mem.readN, extract_read_next _ _ _ (by omega), ih _ _ (by omega) (by omega)]
      congr 1
      rw [BitVec.ofNat_add]
      bv_omega

private theorem extract_read64 (m : Mem) (p : Val) (k : Nat) (lt : k < 8) :
    (m.readSize .q p).extractLsb' (8*k) 8 = m.read (p + BitVec.ofNat 64 k) :=
  extract_readN m p 8 k lt lt

private theorem write64_bytes (m : Mem) (p : Nat) (v : Val) (fits : p+8 ≤ 2^64) :
    bytes (m.writeSize .q (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+8 then UInt8.ofBitVec (v.extractLsb' (8*(q-p)) 8) else bytes m q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+8
  · have byteIdx : q - p < 8 := by omega
    have addr : BitVec.ofNat 64 q = BitVec.ofNat 64 p + BitVec.ofNat 64 (q-p) := by
      rw [← BitVec.ofNat_add, show p+(q-p) = q by omega]
    rw [if_pos written]
    unfold bytes
    rw [if_pos (by omega), addr, read_write64_same _ _ _ _ byteIdx]
  · rw [if_neg written]
    unfold bytes
    by_cases representable : q < 2^64
    · rw [if_pos representable, if_pos representable, read_write64_other]
      intro k hk eq
      rw [← BitVec.ofNat_add] at eq
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable, Nat.mod_eq_of_lt (show p+k < 2^64 by omega)] at natEq
      exact written ⟨by omega, by omega⟩
    · rw [if_neg representable, if_neg representable]

private theorem read64_byte_view (m : Mem) (p k : Nat)
    (kByte : k < 8) (fits : p+k < 2^64) :
    UInt8.ofBitVec ((m.readSize .q (BitVec.ofNat 64 p)).extractLsb' (8*k) 8) = bytes m (p+k) := by
  rw [extract_read64 _ _ _ kByte]
  simp [bytes, fits, BitVec.ofNat_add]

private theorem rangeAddr_nat (space : Val) (j : Nat) :
    rangeAddr space j = BitVec.ofNat 64 (slotAddress space.toNat j) := by
  unfold rangeAddr slotAddress
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat]
  rfl

private theorem littleByte (v : Val) (k : Nat) :
    UInt8.ofBitVec (v.extractLsb' (8*k) 8) = UInt8.ofNat (v.toNat / 256^k) := by
  change UInt8.ofBitVec _ = UInt8.ofBitVec (BitVec.ofNat 8 _)
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem copyRangeBytes (m : Mem) (space : Val) (cursor : Nat)
    (fits : space.toNat + spaceSize ≤ 2^64) (bound : cursor < 12)
    (positive : 0 < cursor) :
    bytes (copyRange m space cursor) = copySlot (bytes m) space.toNat cursor := by
  let p := slotAddress space.toNat cursor
  have fit : p + 16 ≤ 2^64 := by
    unfold p slotAddress
    unfold spaceSize at fits
    omega
  have lower : 16 ≤ p := by unfold p slotAddress; omega
  have after : slotAddress space.toNat (cursor + 1) = p + 16 := by simp [p, slotAddress]; omega
  have preceding (k : Nat) (small : k ≤ 16) :
      BitVec.ofNat 64 p - BitVec.ofNat 64 k = BitVec.ofNat 64 (p - k) := by
    have agree : (p-k)+k = p := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le]
    · simp [Nat.mod_eq_of_lt (show p < 2^64 by omega),
        Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (show p - k < 2^64 by omega)]
    · rw [BitVec.le_def]
      simp [Nat.mod_eq_of_lt (show p < 2^64 by omega),
        Nat.mod_eq_of_lt (show k < 2^64 by omega)]
      omega
  unfold copyRange
  rw [rangeAddr_nat]
  change bytes ((m.writeSize .q (BitVec.ofNat 64 p) (m.readSize .q (BitVec.ofNat 64 p - 16#64))).writeSize .q
    (BitVec.ofNat 64 p + 8) (m.readSize .q (BitVec.ofNat 64 p - 8#64))) = _
  have p8 : BitVec.ofNat 64 p + 8 = BitVec.ofNat 64 (p+8) := (BitVec.ofNat_add _ _).symm
  rw [p8, preceding 16 (by omega), preceding 8 (by omega),
    write64_bytes _ _ _ (by omega), write64_bytes _ _ _ (by omega)]
  funext q
  change (if p+8 ≤ q ∧ q < p+8+8 then
      UInt8.ofBitVec ((m.readSize .q (BitVec.ofNat 64 (p-8))).extractLsb' (8*(q-(p+8))) 8)
    else if p ≤ q ∧ q < p+8 then
      UInt8.ofBitVec ((m.readSize .q (BitVec.ofNat 64 (p-16))).extractLsb' (8*(q-p)) 8)
    else bytes m q) =
    if p ≤ q ∧ q < slotAddress space.toNat (cursor + 1) then bytes m (q-16) else bytes m q
  rw [after]
  by_cases hi : p+8 ≤ q ∧ q < p+8+8
  · rw [if_pos hi, if_pos (show p ≤ q ∧ q < p+16 by omega),
      read64_byte_view _ _ _ (by omega) (by omega)]
    congr 1
    omega
  · rw [if_neg hi]
    by_cases lo : p ≤ q ∧ q < p+8
    · rw [if_pos lo, if_pos (show p ≤ q ∧ q < p+16 by omega),
        read64_byte_view _ _ _ (by omega) (by omega)]
      congr 1
      omega
    · rw [if_neg lo, if_neg (show ¬ (p ≤ q ∧ q < p+16) by omega)]

private theorem copyRangesBytes (m : Mem) (space : Val) (cursor fuel : Nat)
    (fits : space.toNat + spaceSize ≤ 2^64) (bound : cursor < 12) (enough : fuel ≤ cursor) :
    bytes (copyRanges space cursor m fuel) = copySlots space.toNat cursor (bytes m) fuel := by
  induction fuel generalizing cursor m with
  | zero => rfl
  | succ fuel ih =>
    rw [copyRanges, copySlots, ih _ _ (by omega) (by omega), copyRangeBytes _ _ _ fits bound (by omega)]

private theorem singletonBytes (m : Mem) (space : Val) (i : Nat) (pn : Val)
    (fits : space.toNat + spaceSize ≤ 2^64) (bound : i < 12) :
    bytes ((m.writeSize .q (rangeAddr space i) pn).writeSize .q (rangeAddr space i + 8) pn) =
      storeSingleton (bytes m) space.toNat i (UInt64.ofBitVec pn) := by
  let p := slotAddress space.toNat i
  have fit : p + 16 ≤ 2^64 := by
    unfold p slotAddress
    unfold spaceSize at fits
    omega
  have after : slotAddress space.toNat (i + 1) = p + 16 := by simp [p, slotAddress]; omega
  rw [rangeAddr_nat]
  change bytes ((m.writeSize .q (BitVec.ofNat 64 p) pn).writeSize .q (BitVec.ofNat 64 p + 8) pn) = _
  have p8 : BitVec.ofNat 64 p + 8 = BitVec.ofNat 64 (p+8) := (BitVec.ofNat_add _ _).symm
  rw [p8, write64_bytes _ _ _ (by omega), write64_bytes _ _ _ (by omega)]
  funext q
  change (if p+8 ≤ q ∧ q < p+8+8 then UInt8.ofBitVec (pn.extractLsb' (8*(q-(p+8))) 8)
    else if p ≤ q ∧ q < p+8 then UInt8.ofBitVec (pn.extractLsb' (8*(q-p)) 8)
    else bytes m q) =
    if p ≤ q ∧ q < slotAddress space.toNat (i+1) then
      UInt8.ofNat (pn.toNat / 256^((q - p) % 8)) else bytes m q
  rw [after]
  by_cases hi : p+8 ≤ q ∧ q < p+8+8
  · rw [if_pos hi, if_pos (show p ≤ q ∧ q < p+16 by omega), littleByte]
    have index : (q-p) % 8 = q-(p+8) := by omega
    rw [index]
  · rw [if_neg hi]
    by_cases lo : p ≤ q ∧ q < p+8
    · rw [if_pos lo, if_pos (show p ≤ q ∧ q < p+16 by omega), littleByte]
      have index : (q-p) % 8 = q-p := by omega
      rw [index]
    · rw [if_neg lo, if_neg (show ¬ (p ≤ q ∧ q < p+16) by omega)]

theorem byte_bridge : BytesExpected := by
  intro s fits
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.regs.rdi
  let cursor := (insertionCursor s).toNat
  let pn := packet s
  by_cases positive : n ≤ 12 ∧ i ≤ n ∧ i < 12
  · have cursorEq : cursor = min n 11 := by
      unfold cursor insertionCursor
      change (if n = 12 then count s - 1 else count s).toNat = _
      by_cases full : n = 12
      · rw [if_pos full, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ n; omega)]
        change n - 1 = min n 11
        omega
      · rw [if_neg full]
        change n = min n 11
        omega
    have cap : cursor < 12 := by omega
    have arithmetic : (insertionCursor s + 1).toNat = cursor + 1 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change cursor + 1 < 2^64; omega)
    have countAddress : space + 72 = BitVec.ofNat 64 (space.toNat + countOffset) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
      rfl
    have countFits : space.toNat + countOffset + 8 ≤ 2^64 := by
      unfold countOffset
      change space.toNat + 496 ≤ 2^64 at fits
      omega
    have valid : Quic.RangeInsert.valid n i := ⟨positive.1, positive.2.1⟩
    have kept : i < capacity := positive.2.2
    let moved := copyRanges space cursor s.mem (cursor - i)
    let stored := (moved.writeSize .q (rangeAddr space i) pn).writeSize .q (rangeAddr space i + 8) pn
    have viewMoved : bytes moved = copySlots space.toNat cursor (bytes s.mem) (cursor - i) :=
      copyRangesBytes _ _ _ _ fits cap (by omega)
    have viewStored : bytes stored = storeSingleton (bytes moved) space.toNat i (UInt64.ofBitVec pn) :=
      singletonBytes _ _ _ _ fits positive.2.2
    change bytes (if (n ≤ 12 ∧ i ≤ n) ∧ i < 12 then stored.writeSize .q (space + 72) (insertionCursor s + 1)
      else s.mem) = _
    rw [if_pos (show (n ≤ 12 ∧ i ≤ n) ∧ i < 12 from ⟨valid, kept⟩), countAddress, write64_bytes _ _ _ countFits]
    rw [← (loop_refines_reference (bytes s.mem) space.toNat n i (UInt64.ofBitVec pn)).2]
    unfold insert
    rw [if_pos valid, if_pos kept]
    change (fun q => if space.toNat + countOffset ≤ q ∧ q < space.toNat + countOffset + 8 then
        UInt8.ofBitVec ((insertionCursor s + 1).extractLsb' (8 * (q - (space.toNat + countOffset))) 8)
      else bytes stored q) =
      storeCount (storeSingleton (copySlots space.toNat (min n (capacity - 1)) (bytes s.mem)
        (min n (capacity - 1) - i)) space.toNat i (UInt64.ofBitVec pn))
        space.toNat (min n (capacity - 1) + 1)
    simp only [littleByte, arithmetic, viewStored, viewMoved, cursorEq, show capacity - 1 = 11 by decide]
    rfl
  · have inactive : ¬ (Quic.RangeInsert.valid n i ∧ i < capacity) := fun h => positive ⟨h.1.1, h.1.2, h.2⟩
    change bytes (if (n ≤ 12 ∧ i ≤ n) ∧ i < 12 then _ else s.mem) =
      memoryAfter (bytes s.mem) space.toNat n i (UInt64.ofBitVec pn)
    rw [if_neg (show ¬ ((n ≤ 12 ∧ i ≤ n) ∧ i < 12) from inactive)]
    funext q
    exact (if_neg inactive).symm

end Quic.RangeInsert.X86_64
