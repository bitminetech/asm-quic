import Reference.QuicAddRef
import Std.Tactic.BVDecide

namespace Quic.AddRef
abbrev Word := BitVec 64

private theorem offsetFold (p : Word) (i j : Nat) :
    p + BitVec.ofNat 64 (i + j) = p + BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetNat (p : Word) (i : Nat) (h : p.toNat + i < 2 ^ 64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  have small : i < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt h]

private theorem window {Mem : Type} (m : Mem) (p w : Word) (k i : Nat)
    (read : Mem → Word → BitVec 8) (write : Mem → Word → Word → Mem)
    (byte : ∀ m p w i, i < 8 → read (write m p w) (p + BitVec.ofNat 64 i) = littleEndianByte w i)
    (other : ∀ m p w addr, (∀ i, i < 8 → addr ≠ p + BitVec.ofNat 64 i) →
      read (write m p w) addr = read m addr)
    (extent : p.toNat + k + 8 ≤ 2^64) (within : p.toNat + i < 2^64) :
    read (write m (p + BitVec.ofNat 64 k) w) (p + BitVec.ofNat 64 i) =
      if k ≤ i ∧ i < k + 8 then littleEndianByte w (i-k) else read m (p + BitVec.ofNat 64 i) := by
  by_cases inside : k ≤ i ∧ i < k + 8
  · rw [if_pos inside, ← byte _ _ _ _ (by omega), ← offsetFold]
    rw [show k + (i-k) = i by omega]
  · rw [if_neg inside]
    apply other
    intro j hj neq
    rw [← offsetFold] at neq
    have n := congrArg BitVec.toNat neq
    rw [offsetNat p i within, offsetNat p (k+j) (by omega)] at n
    omega

def fromWords (header offsetLength : Word) : FrameRef :=
  ⟨header.extractLsb' 0 8, header.extractLsb' 8 8, header.extractLsb' 16 16,
    header.extractLsb' 32 32, offsetLength⟩

@[simp] theorem header_fromWords (header offsetLength : Word) : (fromWords header offsetLength).header = header := by
  unfold fromWords FrameRef.header
  bv_decide

@[simp] theorem offsetLength_fromWords (header offsetLength : Word) :
    (fromWords header offsetLength).offsetLength = offsetLength := rfl

theorem append_window {Mem : Type} (read : Mem → Word → BitVec 8) (write : Mem → Word → Word → Mem)
    (byte : ∀ m p w i, i < 8 → read (write m p w) (p + BitVec.ofNat 64 i) = littleEndianByte w i)
    (other : ∀ m p w addr, (∀ i, i < 8 → addr ≠ p + BitVec.ofNat 64 i) →
      read (write m p w) addr = read m addr)
    (m : Mem) (p lo hi : Word) (count i : Nat) (room : count < capacity)
    (extent : p.toNat + packetSize ≤ 2 ^ 64) (offset : i < packetSize) :
    let k := slotOffset count
    let final := write (write (write m (p + BitVec.ofNat 64 k) lo)
      (p + BitVec.ofNat 64 (k+8)) hi) (p + BitVec.ofNat 64 48) (BitVec.ofNat 64 (count + 1))
    read final (p + BitVec.ofNat 64 i) =
      append (fun j => read m (p + BitVec.ofNat 64 j)) count (fromWords lo hi) i := by
  let k := slotOffset count
  have bound : k + 16 ≤ packetSize := by
    simp [k, slotOffset, refsOffset, refSize, packetSize, capacity] at *
    omega
  have packetEnd : packetSize = 160 := rfl
  have iFit : p.toNat + i < 2 ^ 64 := by omega
  dsimp only
  rw [window _ _ _ 48 i read write byte other (by omega) iFit]
  by_cases ct : 48 ≤ i ∧ i < 56
  · simp [append, countOffset, ct]
  rw [if_neg ct, window _ _ _ (k+8) i read write byte other (by omega) iFit]
  by_cases right : k + 8 ≤ i ∧ i < k + 16
  · have span : k + 8 ≤ i ∧ i < k + 8 + 8 := by omega
    rw [if_pos span]
    simp only [append, countOffset, refSize, if_neg ct]
    have current : k ≤ i ∧ i < k + 16 := by omega
    change _ = if k ≤ i ∧ i < k + 16 then _ else _
    rw [if_pos current]
    change _ = (fromWords lo hi).byte (i-k)
    simp [FrameRef.byte, show ¬ i-k < 8 by omega, show i-k-8 = i-(k+8) by omega]
  · have span : ¬ (k + 8 ≤ i ∧ i < k + 8 + 8) := by omega
    rw [if_neg span, window _ _ _ k i read write byte other (by omega) iFit]
    by_cases left : k ≤ i ∧ i < k+8
    · have current : k ≤ i ∧ i < k+16 := by omega
      simp only [append, countOffset, refSize, if_neg ct, if_pos left]
      change _ = if k ≤ i ∧ i < k + 16 then _ else _
      rw [if_pos current]
      change _ = (fromWords lo hi).byte (i-k)
      simp [FrameRef.byte, show i-k < 8 by omega]
    · have current : ¬ (k ≤ i ∧ i < k+16) := by omega
      simp only [append, countOffset, refSize, if_neg ct, if_neg left]
      change _ = if k ≤ i ∧ i < k + 16 then _ else _
      rw [if_neg current]

end Quic.AddRef
