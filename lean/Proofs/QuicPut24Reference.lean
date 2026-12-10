import Std.Tactic.BVDecide
import Reference.QuicPut24
namespace Quic.Put24

private theorem byte16 (v : BitVec 64) :
    (UInt8.ofNat (v.toNat / 256 / 256)).toBitVec = (v >>> 16).truncate 8 := by
  simp only [UInt8.ofNat]
  change BitVec.ofNat 8 (v.toNat / 256 / 256) = BitVec.setWidth 8 (v >>> 16)
  rw [← BitVec.ofNat_toNat 8 (v >>> 16), BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

private theorem byte8 (v : BitVec 64) :
    (UInt8.ofNat (v.toNat / 256)).toBitVec = (v >>> 8).truncate 8 := by
  simp only [UInt8.ofNat]
  change BitVec.ofNat 8 (v.toNat / 256) = BitVec.setWidth 8 (v >>> 8)
  rw [← BitVec.ofNat_toNat 8 (v >>> 8), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem reference_bits (v : UInt64) :
    (encode v).map UInt8.toBitVec =
      [(v.toBitVec >>> 16).truncate 8, (v.toBitVec >>> 8).truncate 8, v.toBitVec.truncate 8] := by
  rw [encode_bytes]
  simp only [List.map_cons, List.map_nil]
  change [(UInt8.ofNat (v.toBitVec.toNat / 256 / 256)).toBitVec,
          (UInt8.ofNat (v.toBitVec.toNat / 256)).toBitVec,
          (UInt8.ofNat v.toBitVec.toNat).toBitVec] = _
  rw [byte16, byte8]
  simp only [UInt8.ofNat, List.cons.injEq, true_and]
  exact ⟨BitVec.ofNat_toNat 8 v.toBitVec, trivial⟩


theorem reference_low32 (v : UInt64) :
    (encode v).map UInt8.toBitVec =
      [((v.toBitVec.truncate 32) >>> 16).truncate 8,
       ((v.toBitVec.truncate 32) >>> 8).truncate 8,
       (v.toBitVec.truncate 32).truncate 8] := by
  rw [reference_bits]
  have h16 (b : BitVec 64) : ((b.truncate 32) >>> 16).truncate 8 = (b >>> 16).truncate 8 := by
    ext i hi
    simp [BitVec.getElem_setWidth] <;> omega
  have h8 (b : BitVec 64) : ((b.truncate 32) >>> 8).truncate 8 = (b >>> 8).truncate 8 := by
    ext i hi
    simp [BitVec.getElem_setWidth] <;> omega
  have h0 (b : BitVec 64) : (b.truncate 32).truncate 8 = b.truncate 8 := by
    ext i hi
    simp [BitVec.getElem_setWidth] <;> omega
  simp [h16, h8, h0]

end Quic.Put24
