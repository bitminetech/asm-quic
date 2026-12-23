import Proofs.QuicHpCoreBytes
import Proofs.AsmCrypto.HMACSHA256.ARM64Memory
import Proofs.QuicStreamCreditARM64Memory
import Proofs.QuicHkdfExtractEncoding

namespace Quic.HpCore
open Quic.HkdfExtract (Addr atByte plus)
open Quic.HpMask (zeroInput)
open Quic.StreamCredit.ARM64 (read64_write64 read64_write64_other)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_byte)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

structure CtrLayout (rd : Addr → Addr) (input output counter lo hi : Addr) : Prop where
  size : rd input = 40
  start : rd (input+8) = 24
  count : rd (input+16) = 16
  first : rd (input+24) = 0
  second : rd (input+32) = 0
  capacity : rd output = 40
  low : rd counter = lo
  high : rd (counter+8) = hi

def packed (m : Arm64.Memory) (a lo hi : Addr) : Arm64.Memory :=
  let m := m.write64 (atByte a 80) lo
  let m := m.write64 (atByte a 88) hi
  let m := m.write64 (atByte a 16) 16
  let m := m.write64 (atByte a 0) 40
  let m := m.write64 (atByte a 8) 24
  let m := m.write64 (atByte a 24) 0
  let m := m.write64 (atByte a 32) 0
  let m := m.write64 (atByte a 40) 40
  m

theorem apart (a : Addr) (i j : Nat) (hi : i < 256) (hj : j < 256) (disjoint : i + 8 ≤ j ∨ j + 8 ≤ i) :
    ∀ k < 8, ∀ l < 8, atByte a i + BitVec.ofNat 64 k ≠ atByte a j + BitVec.ofNat 64 l := by
  intro k hk l hl same
  unfold atByte at same
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at same
  have eq := congrArg BitVec.toNat (show BitVec.ofNat 64 (i+k) = BitVec.ofNat 64 (j+l) by bv_omega)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  omega

attribute [local irreducible] Arm64.Memory.read64 Arm64.Memory.write64

theorem packed_values (m : Arm64.Memory) (a lo hi : Addr) :
    CtrLayout (packed m a lo hi).read64 a (a+40) (a+80) lo hi := by
  have add : a+80+8 = atByte a 88 := by rw [BitVec.add_assoc];rfl
  constructor
  · have zero : a = atByte a 0 := by simp [atByte]
    refine (congrArg (packed m a lo hi).read64 zero).trans ?_
    dsimp only [packed]
    rw [read64_write64_other _ _ _ _ (apart a 0 40 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 0 32 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 0 24 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 0 8 (by decide) (by decide) (by decide))]
    exact read64_write64 _ _ _
  · change (packed m a lo hi).read64 (atByte a 8) = _
    dsimp only [packed]
    rw [read64_write64_other _ _ _ _ (apart a 8 40 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 8 32 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 8 24 (by decide) (by decide) (by decide))]
    exact read64_write64 _ _ _
  · change (packed m a lo hi).read64 (atByte a 16) = _
    dsimp only [packed]
    rw [read64_write64_other _ _ _ _ (apart a 16 40 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 16 32 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 16 24 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 16 8 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 16 0 (by decide) (by decide) (by decide))]
    exact read64_write64 _ _ _
  · change (packed m a lo hi).read64 (atByte a 24) = _
    dsimp only [packed]
    rw [read64_write64_other _ _ _ _ (apart a 24 40 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 24 32 (by decide) (by decide) (by decide))]
    exact read64_write64 _ _ _
  · change (packed m a lo hi).read64 (atByte a 32) = _
    dsimp only [packed]
    rw [read64_write64_other _ _ _ _ (apart a 32 40 (by decide) (by decide) (by decide))]
    exact read64_write64 _ _ _
  · change (packed m a lo hi).read64 (atByte a 40) = _
    dsimp only [packed]
    exact read64_write64 _ _ _
  · change (packed m a lo hi).read64 (atByte a 80) = _
    dsimp only [packed]
    rw [read64_write64_other _ _ _ _ (apart a 80 40 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 80 32 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 80 24 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 80 8 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 80 0 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 80 16 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 80 88 (by decide) (by decide) (by decide))]
    exact read64_write64 _ _ _
  · rw [add]
    change (packed m a lo hi).read64 (atByte a 88) = _
    dsimp only [packed]
    rw [read64_write64_other _ _ _ _ (apart a 88 40 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 88 32 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 88 24 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 88 8 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 88 0 (by decide) (by decide) (by decide))]
    rw [read64_write64_other _ _ _ _ (apart a 88 16 (by decide) (by decide) (by decide))]
    exact read64_write64 _ _ _

theorem CtrLayout.encoded {m : Arm64.Memory} {a b c lo hi : Addr}
    (h : CtrLayout m.read64 a b c lo hi) : EncodedByteList m a zeroInput := by
  refine ⟨h.size,h.start,h.count,?_⟩
  intro i
  have bound : i.val < 16 := i.isLt
  change m.read8 (atByte a (24+i.val)) = zeroInput.bytes[i.val]!.toBitVec
  have zero : zeroInput.bytes[i.val]!.toBitVec = 0 := by
    rw [getElem!_pos zeroInput.bytes i.val i.isLt,ByteArray.getElem_eq_getElem_data]
    simp [zeroInput]
  rw [zero]
  by_cases front : i.val < 8
  · rw [← plus]
    have eq := read64_byte m (a+24) ⟨i.val,front⟩
    rw [h.first] at eq
    exact eq.symm.trans (by simp)
  · have off : 24+i.val = 32+(i.val-8) := by omega
    rw [off,← plus]
    have eq := read64_byte m (a+32) ⟨i.val-8,by omega⟩
    rw [h.second] at eq
    exact eq.symm.trans (by simp)

theorem bytePair (m : Arm64.Memory) (a : Addr) (i : Fin 16) :
    m.read8 (atByte a i.val) = if i.val < 8 then (m.read64 a).extractLsb' (8 * i.val) 8
      else (m.read64 (a+8)).extractLsb' (8 * (i.val-8)) 8 := by
  split
  · next h => exact (read64_byte m a ⟨i.val,h⟩).symm
  · next h =>
    have eq : atByte a i.val = atByte (atByte a 8) (i.val-8) := by
      rw [plus,show 8+(i.val-8) = i.val by omega]
    rw [eq]; exact (read64_byte m (a+8) ⟨i.val-8,by omega⟩).symm

end Quic.HpCore
