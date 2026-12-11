import Expected.QuicRangesRemoveX86Bytes
import Proofs.QuicRangesRemoveReference
import Proofs.QuicRangesRemoveX86Iteration
import Std.Tactic.BVDecide

namespace Quic.RangesRemove.X86_64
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

private theorem copyRange_bytes (m : Mem) (space : Val) (cap cursor : Nat)
    (fits : space.toNat + listSize cap ≤ 2^64) (bound : cursor + 1 < cap) :
    bytes (copyRange m space cursor) = copySlot (bytes m) space.toNat cursor := by
  let p := slotAddress space.toNat cursor
  let source := p + 16
  have fit : p+32 ≤ 2^64 := by
    unfold p slotAddress
    unfold listSize at fits
    omega
  have sourceAddr : slotAddress space.toNat (cursor+1) = source := by
    simp [source, p, slotAddress]
    omega
  unfold copyRange
  rw [rangeAddr_nat, rangeAddr_nat, sourceAddr]
  let lo := m.writeSize .q (BitVec.ofNat 64 p) (m.readSize .q (BitVec.ofNat 64 source))
  change bytes (lo.writeSize .q (BitVec.ofNat 64 p + 8)
    (lo.readSize .q (BitVec.ofNat 64 source + 8))) = _
  have secondDst : BitVec.ofNat 64 p + 8 = BitVec.ofNat 64 (p+8) := by exact (BitVec.ofNat_add _ _).symm
  have secondSrc : BitVec.ofNat 64 source + 8 = BitVec.ofNat 64 (source+8) := by exact (BitVec.ofNat_add _ _).symm
  have readHi : lo.readSize .q (BitVec.ofNat 64 (source+8)) = m.readSize .q (BitVec.ofNat 64 (source+8)) := by
    unfold Mem.readSize
    apply Mem.readN_congr
    intro i hi
    apply read_write64_other
    intro k hk eq
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
    change i < 8 at hi
    have natEq := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show source+8+i < 2^64 by unfold source; omega),
      Nat.mod_eq_of_lt (show p+k < 2^64 by omega)] at natEq
    unfold source at natEq
    omega
  rw [secondDst, secondSrc, readHi, write64_bytes _ _ _ (by omega)]
  dsimp only [lo]
  rw [write64_bytes _ _ _ (by omega)]
  funext q
  change (if p+8 ≤ q ∧ q < p+8+8 then
      UInt8.ofBitVec ((m.readSize .q (BitVec.ofNat 64 (source+8))).extractLsb' (8*(q-(p+8))) 8)
    else if p ≤ q ∧ q < p+8 then
      UInt8.ofBitVec ((m.readSize .q (BitVec.ofNat 64 source)).extractLsb' (8*(q-p)) 8)
    else bytes m q) = _
  change _ = if p ≤ q ∧ q < slotAddress space.toNat (cursor+1) then bytes m (q+16) else bytes m q
  rw [sourceAddr]
  by_cases hi : p+8 ≤ q ∧ q < p+8+8
  · rw [if_pos hi, if_pos (show p ≤ q ∧ q < source by unfold source; omega),
      read64_byte_view _ _ _ (by omega) (by unfold source; omega)]
    congr 1
    unfold source
    omega
  · rw [if_neg hi]
    by_cases lo : p ≤ q ∧ q < p+8
    · rw [if_pos lo, if_pos (show p ≤ q ∧ q < source by unfold source; omega),
        read64_byte_view _ _ _ (by omega) (by unfold source; omega)]
      congr 1
      unfold source
      omega
    · rw [if_neg lo, if_neg (show ¬ (p ≤ q ∧ q < source) by unfold source; omega)]

private theorem copyRanges_bytes (m : Mem) (space : Val) (cap cursor fuel : Nat)
    (fits : space.toNat + listSize cap ≤ 2^64) (bound : cursor + fuel < cap) :
    bytes (copyRanges space cursor m fuel) = copySlots space.toNat cursor (bytes m) fuel := by
  induction fuel generalizing cursor m with
  | zero => rfl
  | succ fuel ih =>
    rw [copyRanges, copySlots, ih _ _ (by omega), copyRange_bytes _ _ _ _ fits (by omega)]

private theorem writeByte_view (m : Mem) (p : Val) (v : Val) :
    bytes (m.writeSize .b p v) =
      fun a => if a = p.toNat then UInt8.ofBitVec (v.extractLsb' 0 8) else bytes m a := by
  funext a
  by_cases same : a = p.toNat
  · subst a
    have h := p.isLt
    simp [bytes, h, Mem.writeSize, Mem.writeN, Mem.read_write_same, Size.bytes,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]
  · rw [if_neg same]
    unfold bytes
    by_cases fit : a < 2^64
    · rw [if_pos fit, if_pos fit, Mem.writeSize, show Size.b.bytes = 1 by rfl, Mem.writeN]
      rw [Mem.writeN, Mem.read_write_ne]
      intro eq
      have equal := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at equal
      exact same equal
    · simp [fit]

theorem byte_bridge : BytesExpected := by
  intro s fits
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.regs.rdi
  let cap := (capacity s).toNat
  have decl : Quic.RangesRemove.count (bytes s.mem) space.toNat = n := by
    have h := space.isLt
    simp [Quic.RangesRemove.count, X86_64.count, n, space, bytes, h,
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  by_cases ok : n ≤ cap ∧ i < n
  · have nSmall : n < 256 := by
      change ((s.mem.read s.regs.rdi).zeroExtend 64).toNat < 256
      rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
      exact (s.mem.read s.regs.rdi).isLt
    have wordLow : (Value.trunc .b (Value.trunc .d (Value.trunc .d (count s)-1))).extractLsb' 0 8 =
        BitVec.ofNat 8 (n-1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Value.trunc, Size.mask, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]
      change ((((2^64 - 1 + (n &&& (2^32-1))) % 2^64) &&& (2^32-1)) &&& (2^8-1)) % 2^8 =
        (n-1) % 2^8
      simp only [Nat.and_two_pow_sub_one_eq_mod]
      omega
    have active : i + (n - 1 - i) < cap := by omega
    let moved := copyRanges space i s.mem (n - 1 - i)
    have viewMoved : bytes moved = copySlots space.toNat i (bytes s.mem) (n - 1 - i) :=
      copyRanges_bytes s.mem space cap i (n - 1 - i) fits active
    change bytes (if n ≤ cap ∧ i < n then
      moved.writeSize .b space (Value.trunc .b (Value.trunc .d (Value.trunc .d (count s)-1)))
      else s.mem) = _
    rw [if_pos ok, writeByte_view, wordLow, viewMoved]
    funext address
    have reference := (loop_refines_reference (bytes s.mem) space.toNat i cap).2 address
    rw [← reference]
    simp [remove, decl, ok, storeCount]
    rfl
  · funext address
    change bytes (if n ≤ cap ∧ i < n then _ else s.mem) address =
      byteAfter (bytes s.mem) space.toNat i cap address
    rw [if_neg ok]
    simp [byteAfter, Quic.RangesRemove.status, decl, ok]

end Quic.RangesRemove.X86_64
