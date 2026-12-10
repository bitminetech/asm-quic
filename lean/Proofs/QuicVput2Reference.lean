import Std.Tactic.BVDecide
import Reference.QuicVput2

namespace Quic.Vput2

private theorem byte8 (v : BitVec 64) :
    (UInt8.ofNat (v.toNat / 256)).toBitVec = (v >>> 8).truncate 8 := by
  simp only [UInt8.ofNat]
  change BitVec.ofNat 8 (v.toNat / 256) = BitVec.setWidth 8 (v >>> 8)
  rw [← BitVec.ofNat_toNat 8 (v >>> 8), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem reference_bits (v : UInt64) (bound : v.toNat < 16384) :
    (encode v bound).map UInt8.toBitVec =
      [((v.toBitVec >>> 8).truncate 8) ||| 0x40, v.toBitVec.truncate 8] := by
  rw [encode_bytes]
  simp only [List.map_cons, List.map_nil]
  have h (b : BitVec 64) (hb : b.toNat < 16384) :
      (UInt8.ofNat (64 + b.toNat / 256)).toBitVec = ((b >>> 8).truncate 8) ||| 0x40 := by
    have h1 : b < 16384#64 := by simpa [BitVec.lt_def] using hb
    have h2 : ((b >>> 8).truncate 8) < 64#8 := by bv_decide
    rw [show (UInt8.ofNat (64 + b.toNat / 256)).toBitVec =
      64#8 + (UInt8.ofNat (b.toNat / 256)).toBitVec by
        simp [UInt8.ofNat, BitVec.ofNat_add]]
    rw [byte8]
    bv_decide
  change [(UInt8.ofNat (64 + v.toBitVec.toNat / 256)).toBitVec,
    (UInt8.ofNat v.toBitVec.toNat).toBitVec] = _
  rw [h v.toBitVec bound]
  simp only [UInt8.ofNat, List.cons.injEq, true_and]
  exact ⟨BitVec.ofNat_toNat 8 v.toBitVec, trivial⟩

end Quic.Vput2
