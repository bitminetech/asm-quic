import Expected.QuicRangesRemoveARM64Bytes
import Proofs.QuicRangesRemoveReference
import Std.Tactic.BVDecide

namespace Quic.RangesRemove.ARM64
open Arm64

private theorem read8_write8_same (m : Memory) (p : Word) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Memory.read8, Memory.write8]

private theorem read8_write8_other (m : Memory) (p q : Word) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

private theorem read8_write64_other (m : Memory) (p q v : Word)
    (outside : ∀ k : Nat, k < 8 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write64 p v).read8 q = m.read8 q := by
  unfold Memory.write64
  rw [read8_write8_other _ _ _ _ (outside 7 (by decide)),
    read8_write8_other _ _ _ _ (outside 6 (by decide)),
    read8_write8_other _ _ _ _ (outside 5 (by decide)),
    read8_write8_other _ _ _ _ (outside 4 (by decide)),
    read8_write8_other _ _ _ _ (outside 3 (by decide)),
    read8_write8_other _ _ _ _ (outside 2 (by decide)),
    read8_write8_other _ _ _ _ (outside 1 (by decide)),
    read8_write8_other _ _ _ _ (outside 0 (by decide))]

private theorem read8_write64_same (m : Memory) (p v : Word) (k : Nat) (lt : k < 8) :
    (m.write64 p v).read8 (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have different (i j : Word) (h : i ≠ j) : p + i ≠ p + j := by
    intro eq
    apply h
    bv_omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k <;>
    simp [Memory.write64, read8_write8_same, read8_write8_other, different]

private theorem extract_read64 (m : Memory) (p : Word) (k : Nat) (lt : k < 8) :
    (m.read64 p).extractLsb' (8*k) 8 = m.read8 (p + BitVec.ofNat 64 k) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k <;>
    simp only [Memory.read64, BitVec.add_zero]
  all_goals
    generalize m.read8 p = b0
    generalize m.read8 (p + 1#64) = b1
    generalize m.read8 (p + 2#64) = b2
    generalize m.read8 (p + 3#64) = b3
    generalize m.read8 (p + 4#64) = b4
    generalize m.read8 (p + 5#64) = b5
    generalize m.read8 (p + 6#64) = b6
    generalize m.read8 (p + 7#64) = b7
    bv_decide

private theorem write64_bytes (m : Memory) (p : Nat) (v : Word) (fits : p+8 ≤ 2^64) :
    bytes (m.write64 (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+8 then UInt8.ofBitVec (v.extractLsb' (8*(q-p)) 8) else bytes m q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+8
  · have byteIdx : q - p < 8 := by omega
    have addr : BitVec.ofNat 64 q = BitVec.ofNat 64 p + BitVec.ofNat 64 (q-p) := by
      rw [← BitVec.ofNat_add, show p+(q-p) = q by omega]
    rw [if_pos written]
    unfold bytes
    rw [if_pos (by omega), addr, read8_write64_same _ _ _ _ byteIdx]
  · rw [if_neg written]
    unfold bytes
    by_cases representable : q < 2^64
    · rw [if_pos representable, if_pos representable, read8_write64_other]
      intro k hk eq
      rw [← BitVec.ofNat_add] at eq
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable, Nat.mod_eq_of_lt (show p+k < 2^64 by omega)] at natEq
      exact written ⟨by omega, by omega⟩
    · rw [if_neg representable, if_neg representable]

private theorem read64_byte_view (m : Memory) (p k : Nat)
    (kByte : k < 8) (fits : p+k < 2^64) :
    UInt8.ofBitVec ((m.read64 (BitVec.ofNat 64 p)).extractLsb' (8*k) 8) = bytes m (p+k) := by
  rw [extract_read64 _ _ _ kByte]
  simp [bytes, fits, BitVec.ofNat_add]

private theorem rangeAddr_nat (space : Word) (j : Nat) :
    rangeAddr space j = BitVec.ofNat 64 (slotAddress space.toNat j) := by
  unfold rangeAddr slotAddress
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat]
  rfl

private theorem copyRange_bytes (m : Memory) (space : Word) (cap cursor : Nat)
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
  change bytes ((m.write64 (BitVec.ofNat 64 p) (m.read64 (BitVec.ofNat 64 source))).write64
    (BitVec.ofNat 64 p + 8) (m.read64 (BitVec.ofNat 64 source + 8))) = _
  have secondDst : BitVec.ofNat 64 p + 8 = BitVec.ofNat 64 (p+8) := by exact (BitVec.ofNat_add _ _).symm
  have secondSrc : BitVec.ofNat 64 source + 8 = BitVec.ofNat 64 (source+8) := by exact (BitVec.ofNat_add _ _).symm
  rw [secondDst, secondSrc, write64_bytes _ _ _ (by omega), write64_bytes _ _ _ (by omega)]
  funext q
  change (if p+8 ≤ q ∧ q < p+8+8 then
      UInt8.ofBitVec ((m.read64 (BitVec.ofNat 64 (source+8))).extractLsb' (8*(q-(p+8))) 8)
    else if p ≤ q ∧ q < p+8 then
      UInt8.ofBitVec ((m.read64 (BitVec.ofNat 64 source)).extractLsb' (8*(q-p)) 8)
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

private theorem copyRanges_bytes (m : Memory) (space : Word) (cap cursor fuel : Nat)
    (fits : space.toNat + listSize cap ≤ 2^64) (bound : cursor + fuel < cap) :
    bytes (copyRanges space cursor m fuel) = copySlots space.toNat cursor (bytes m) fuel := by
  induction fuel generalizing cursor m with
  | zero => rfl
  | succ fuel ih =>
    rw [copyRanges, copySlots, ih _ _ (by omega), copyRange_bytes _ _ _ _ fits (by omega)]

private theorem writeByte_view (m : Memory) (p : Word) (v : BitVec 8) :
    bytes (m.write8 p v) =
      fun a => if a = p.toNat then UInt8.ofBitVec v else bytes m a := by
  funext a
  by_cases same : a = p.toNat
  · subst a
    have h := p.isLt
    simp [bytes, h, Memory.read8, Memory.write8]
  · rw [if_neg same]
    unfold bytes
    by_cases fit : a < 2^64
    · have different : BitVec.ofNat 64 a ≠ p := by
        intro eq
        have equal := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at equal
        exact same equal
      simp [fit, Memory.read8, Memory.write8, different]
    · simp [fit]

theorem byte_bridge : BytesExpected := by
  intro s fits
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.readReg64 (.gpr 0)
  let cap := (capacity s).toNat
  have decl : Quic.RangesRemove.count (bytes s.mem) space.toNat = n := by
    have h : (s.readReg64 (.gpr 0#5)).toNat < 18446744073709551616 := space.isLt
    simp [Quic.RangesRemove.count, ARM64.count, n, space, bytes, h,
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  by_cases ok : n ≤ cap ∧ i < n
  · have arithmetic : (count s - 1).toNat = n - 1 := by
      have h := (count s).isLt
      simp only [BitVec.toNat_sub]
      change (2^64 - 1 + n) % 2^64 = n - 1
      omega
    have wordLow : ((count s - 1).setWidth 8) = BitVec.ofNat 8 (n-1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, arithmetic, BitVec.toNat_ofNat]
    have active : i + (n - 1 - i) < cap := by omega
    let moved := copyRanges space i s.mem (n - 1 - i)
    have viewMoved : bytes moved = copySlots space.toNat i (bytes s.mem) (n - 1 - i) :=
      copyRanges_bytes s.mem space cap i (n - 1 - i) fits active
    change bytes (if n ≤ cap ∧ i < n then moved.write8 space ((count s-1).setWidth 8) else s.mem) = _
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

end Quic.RangesRemove.ARM64
