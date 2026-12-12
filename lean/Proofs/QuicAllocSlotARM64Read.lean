import Proofs.QuicAllocSlotARM64Memory
import Proofs.QuicAllocSlotBounds

namespace Quic.AllocSlot.ARM64
open Arm64 Quic.Baseline Registered

def readByte (m : Memory) (a : Word) (j : Nat) : UInt8 :=
  UInt8.ofBitVec (m.read8 (a + BitVec.ofNat 64 j))

private theorem leByte (m : Memory) (a : Word) (width : Nat)
    (valid : a.toNat + width ≤ 2^64) :
    readLE (bytes m) a.toNat width =
      EthLib.Base.ByteOrder.ofLE (Vector.ofFn (fun j : Fin width => readByte m a j.val)) := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro i hi
  have fits : a.toNat + i < 2^64 := by omega
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  simp [bytes, fits, readByte, BitVec.ofNat_add]

private theorem appendNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem le32 (m : Memory) (a : Word) (valid : a.toNat + 4 ≤ 2^64) :
    readLE (bytes m) a.toNat 4 = (m.read32 a).toNat := by
  rw [leByte m a 4 valid]
  rw [EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList]
  simp only [Memory.read32, appendNat, BitVec.add_zero, Nat.reducePow]
  simp only [Vector.ofFn, Array.toList_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_zero, Fin.val_succ, readByte, UInt8.toNat,
    BitVec.add_zero, Nat.reduceAdd]
  omega

theorem le64 (m : Memory) (a : Word) (valid : a.toNat + 8 ≤ 2^64) :
    readLE (bytes m) a.toNat 8 = (m.read64 a).toNat := by
  rw [leByte m a 8 valid]
  rw [EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList]
  simp only [Memory.read64, appendNat, BitVec.add_zero, Nat.reducePow]
  simp only [Vector.ofFn, Array.toList_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_zero, Fin.val_succ, readByte, UInt8.toNat,
    BitVec.add_zero, Nat.reduceAdd]
  omega

theorem freeWord (p : Public) (m : Memory) (index : Nat) (bound : index < p.count)
    (stride : supportedStride p.stride) (fit : p.tableRegion.Valid) :
    available (tableBytes (bytes m) p.table.toNat) p.stride index =
      (m.read32 (p.table + BitVec.ofNat 64 (index * p.stride) + 4) == 0) := by
  let offset := index * p.stride
  let address := p.table + BitVec.ofNat 64 offset + 4
  have small : 8 ≤ p.stride := by rcases stride with h | h <;> omega
  have extent : offset + 4 + 4 ≤ p.tableRegion.size := slotExtent bound (by omega)
  have aw : address = p.table + BitVec.ofNat 64 (offset + 4) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have room := fitsOffset fit extent (by decide : 0 < 4)
  have limits : address.toNat + 4 ≤ 2^64 := by
    rw [aw]
    exact Nat.le_trans room.2 fit
  have nonwrap : address.toNat = p.table.toNat + (offset + 4) := by
    rw [aw, toNat_offset]
    unfold Region.Valid at fit
    change p.table.toNat + p.tableRegion.size ≤ 2 ^ 64 at fit
    omega
  have expand : readLE (tableBytes (bytes m) p.table.toNat) (offset + 4) 4 =
      readLE (bytes m) address.toNat 4 := by
    rw [nonwrap]
    unfold readLE tableBytes
    simp only [Nat.add_assoc]
  unfold available
  change (readLE (tableBytes (bytes m) p.table.toNat) (offset + 4) 4 == 0) = _
  rw [expand, le32 m address limits]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩

end Quic.AllocSlot.ARM64
