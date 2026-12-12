import Expected.QuicRangesAddARM64
import Proofs.QuicRangesAddByteOrder

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline
open Quic.RangesAdd.Registered (Word)

/-- Read a reference word directly from the eight bytes used by ARM64 LDR. -/
theorem readWord_machine (m : Memory) (addr : Nat) (fits : addr + 8 ≤ 2 ^ 64) :
    readWord (memoryBytes m) addr = m.read64 (BitVec.ofNat 64 addr) := by
  have byte (i : Fin 8) :
      memoryBytes m (addr + i.val) =
        UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 addr + BitVec.ofNat 64 i.val)) := by
    have inside : addr + i.val < 2 ^ 64 := by have := i.isLt; omega
    simp [memoryBytes, inside, BitVec.ofNat_add]
  unfold readWord
  simp only [byte]
  rw [littleEndian64]
  rfl

theorem requestAt_machine (m : Memory) (addr : Nat) (fits : addr + 24 ≤ 2 ^ 64) :
    requestAt (memoryBytes m) addr =
      ⟨⟨m.read64 (BitVec.ofNat 64 addr), m.read64 (BitVec.ofNat 64 addr + 8)⟩,
        (m.read64 (BitVec.ofNat 64 addr + 16)).toNat⟩ := by
  simp only [requestAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 16 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem entryAt_machine (m : Memory) (addr : Nat) (fits : addr + 16 ≤ 2 ^ 64) :
    entryAt (memoryBytes m) addr =
      ⟨m.read64 (BitVec.ofNat 64 addr), m.read64 (BitVec.ofNat 64 addr + 8)⟩ := by
  simp only [entryAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem count_machine (m : Memory) (addr : Nat) (representable : addr < 2 ^ 64) :
    RangesRemove.count (memoryBytes m) addr = (m.read8 (BitVec.ofNat 64 addr)).toNat := by
  simp [RangesRemove.count, memoryBytes, representable]

theorem active_machine (m : Memory) (addr : Nat)
    (fits : addr + RangesRemove.listSize (RangesRemove.count (memoryBytes m) addr) ≤ 2 ^ 64) :
    active (memoryBytes m) addr =
      (List.range (m.read8 (BitVec.ofNat 64 addr)).toNat).map (fun i =>
        let slot := BitVec.ofNat 64 (RangesRemove.slotAddress addr i)
        ⟨m.read64 slot, m.read64 (slot + 8)⟩) := by
  have representable : addr < 2 ^ 64 := by
    simp [RangesRemove.listSize] at fits
    omega
  unfold active
  conv => rhs; rw [← count_machine m addr representable]
  apply List.map_congr_left
  intro i member
  apply entryAt_machine
  have before := List.mem_range.mp member
  simp [RangesRemove.slotAddress, RangesRemove.listSize] at fits ⊢
  omega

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

theorem write64_machine (m : Memory) (p : Nat) (v : Word) (fits : p+8 ≤ 2^64) :
    memoryBytes (m.write64 (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+8 then (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD (q-p) 0 else memoryBytes m q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+8
  · have byteIdx : q - p < 8 := by omega
    have addr : BitVec.ofNat 64 q = BitVec.ofNat 64 p + BitVec.ofNat 64 (q-p) := by
      rw [← BitVec.ofNat_add, show p+(q-p) = q by omega]
    rw [if_pos written]
    unfold memoryBytes
    rw [if_pos (by omega), addr, read8_write64_same _ _ _ _ byteIdx, littleEndian_byte _ _ byteIdx]
  · rw [if_neg written]
    unfold memoryBytes
    by_cases representable : q < 2^64
    · rw [if_pos representable, if_pos representable, read8_write64_other]
      intro k hk eq
      rw [← BitVec.ofNat_add] at eq
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable, Nat.mod_eq_of_lt (show p+k < 2^64 by omega)] at natEq
      exact written ⟨by omega, by omega⟩
    · rw [if_neg representable, if_neg representable]

theorem write8_machine (m : Memory) (p : Nat) (v : BitVec 8) (fits : p < 2 ^ 64) :
    memoryBytes (m.write8 (BitVec.ofNat 64 p) v) =
      fun q => if q = p then UInt8.ofBitVec v else memoryBytes m q := by
  funext q
  by_cases eq : q = p
  · subst q
    simp [memoryBytes, fits, read8_write8_same]
  · by_cases representable : q < 2 ^ 64
    · have distinct : BitVec.ofNat 64 q ≠ BitVec.ofNat 64 p := by
        intro same
        apply eq
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt representable] using
          congrArg BitVec.toNat same
      simp [memoryBytes, representable, eq, read8_write8_other, distinct]
    · simp [memoryBytes, representable, eq]

/-- The three final stores update the count and the two words of the selected slot. -/
theorem final_stores_bytes (m : Memory) (base slot : Nat) (v : Interval) (count : BitVec 8)
    (interior : base < slot) (fits : slot + 16 ≤ 2 ^ 64) :
    let writtenStart := m.write64 (BitVec.ofNat 64 slot) v.start
    let writtenStop := writtenStart.write64 (BitVec.ofNat 64 (slot + 8)) v.stop
    memoryBytes (writtenStop.write8 (BitVec.ofNat 64 base) count) =
      fun q => if q = base then UInt8.ofBitVec count
        else if slot ≤ q ∧ q < slot + 8 then (EthLib.Base.ByteOrder.toLE 8 v.start.toNat).getD (q-slot) 0
        else if slot + 8 ≤ q ∧ q < slot + 16 then (EthLib.Base.ByteOrder.toLE 8 v.stop.toNat).getD (q-slot-8) 0
        else memoryBytes m q := by
  dsimp only
  rw [write8_machine _ _ _ (by omega), write64_machine _ _ _ (by omega),
    write64_machine _ _ _ (by omega)]
  funext q
  by_cases inStart : slot ≤ q ∧ q < slot + 8
  · have outside : ¬ (slot + 8 ≤ q ∧ q < slot + 8 + 8) := by omega
    simp [inStart, outside]
  · have stopLen : slot + 8 + 8 = slot + 16 := by omega
    simp [inStart, stopLen, Nat.sub_add_eq]

end Quic.RangesAdd.ARM64
