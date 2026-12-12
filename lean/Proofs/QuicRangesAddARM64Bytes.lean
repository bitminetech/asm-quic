import Expected.QuicRangesAddARM64
import Proofs.QuicRangesAddByteOrder

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline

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

end Quic.RangesAdd.ARM64
