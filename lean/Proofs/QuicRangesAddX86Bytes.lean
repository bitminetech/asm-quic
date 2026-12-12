import Expected.QuicRangesAddX86_64
import Proofs.QuicRangesAddByteOrder

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline

/-- Read a reference word directly from the eight bytes used by x86-64 MOV. -/
theorem readWord_machine (m : Mem) (addr : Nat) (fits : addr + 8 ≤ 2 ^ 64) :
    readWord (memoryBytes m) addr = m.readSize .q (BitVec.ofNat 64 addr) := by
  have byte (i : Fin 8) :
      memoryBytes m (addr + i.val) =
        UInt8.ofBitVec (m.read (BitVec.ofNat 64 addr + BitVec.ofNat 64 i.val)) := by
    have inside : addr + i.val < 2 ^ 64 := by have := i.isLt; omega
    simp [memoryBytes, inside, BitVec.ofNat_add]
  unfold readWord
  simp only [byte]
  rw [littleEndian64, Mem.readSize]
  simp only [Size.bytes, Mem.readN, BitVec.add_assoc]
  let p := BitVec.ofNat 64 addr
  let b : Nat → BitVec 8
    | 0 => m.read p
    | i + 1 => m.read (p + BitVec.ofNat 64 (i + 1))
  conv => lhs; change b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ m.read (p + 0#64)
  rw [BitVec.add_zero]
  let push (v : Val) (i : Nat) := (v <<< (8 : Nat)) ||| (b i).setWidth 64
  change b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0 =
    push (push (push (push (push (push (push (push 0#64 7) 6) 5) 4) 3) 2) 1) 0
  simp only [push, BitVec.zero_shiftLeft, BitVec.zero_or,
    ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

theorem requestAt_machine (m : Mem) (addr : Nat) (fits : addr + 24 ≤ 2 ^ 64) :
    requestAt (memoryBytes m) addr =
      ⟨⟨m.readSize .q (BitVec.ofNat 64 addr), m.readSize .q (BitVec.ofNat 64 addr + 8)⟩,
        (m.readSize .q (BitVec.ofNat 64 addr + 16)).toNat⟩ := by
  simp only [requestAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 16 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem entryAt_machine (m : Mem) (addr : Nat) (fits : addr + 16 ≤ 2 ^ 64) :
    entryAt (memoryBytes m) addr =
      ⟨m.readSize .q (BitVec.ofNat 64 addr), m.readSize .q (BitVec.ofNat 64 addr + 8)⟩ := by
  simp only [entryAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem count_machine (m : Mem) (addr : Nat) (representable : addr < 2 ^ 64) :
    RangesRemove.count (memoryBytes m) addr = (m.read (BitVec.ofNat 64 addr)).toNat := by
  simp [RangesRemove.count, memoryBytes, representable]

theorem active_machine (m : Mem) (addr : Nat)
    (fits : addr + RangesRemove.listSize (RangesRemove.count (memoryBytes m) addr) ≤ 2 ^ 64) :
    active (memoryBytes m) addr =
      (List.range (m.read (BitVec.ofNat 64 addr)).toNat).map (fun i =>
        let slot := BitVec.ofNat 64 (RangesRemove.slotAddress addr i)
        ⟨m.readSize .q slot, m.readSize .q (slot + 8)⟩) := by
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

end Quic.RangesAdd.X86_64
