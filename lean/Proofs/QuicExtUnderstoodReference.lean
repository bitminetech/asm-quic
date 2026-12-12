import Expected.QuicExtUnderstoodReference
import Std.Tactic.BVDecide

namespace Quic.ExtUnderstood

theorem reference_correct : ReferenceExpected := by
  intro oid
  match oid with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp [reference, understood, allowedOids]
  | [a, b, c] =>
    by_cases ha : a = 0x55
    · by_cases hb : b = 0x1d
      · subst a
        subst b
        simp [reference, understood, allowedOids]
      · simp [reference, understood, allowedOids, hb]
    · simp [reference, understood, allowedOids, ha]

theorem mask_evaluates (b : BitVec 8) (h : b ≤ 37) :
    (if (1#64 <<< (b.zeroExtend 64 &&& 63)) &&& 0x28000ac000 ≠ 0 then 1#64 else 0) =
    (if b = 14 ∨ b = 15 ∨ b = 17 ∨ b = 19 ∨ b = 35 ∨ b = 37 then 1#64 else 0) := by
  bv_decide

end Quic.ExtUnderstood

namespace Quic.ExtUnderstood

theorem reference_bytes (a b c : BitVec 8) :
    (reference [UInt8.ofBitVec a, UInt8.ofBitVec b, UInt8.ofBitVec c]).2 =
    if a = 0x55 ∧ b = 0x1d ∧ (c = 14 ∨ c = 15 ∨ c = 17 ∨ c = 19 ∨ c = 35 ∨ c = 37)
    then 1 else 0 := by
  rw [reference_correct]
  simp [allowedOids, ← UInt8.toBitVec_inj, and_or_left]

end Quic.ExtUnderstood

namespace Quic.ExtUnderstood

theorem fixture_correspondence (a b c : BitVec 8) :
    let x : BitVec 24 := a ++ (b ++ c)
    reference [UInt8.ofBitVec a, UInt8.ofBitVec b, UInt8.ofBitVec c] =
      (0, if x = 0x551d0e ∨ x = 0x551d0f ∨ x = 0x551d11 ∨
        x = 0x551d13 ∨ x = 0x551d23 ∨ x = 0x551d25 then 1 else 0) := by
  dsimp only
  have status : (reference [UInt8.ofBitVec a, UInt8.ofBitVec b, UInt8.ofBitVec c]).1 = 0 := rfl
  apply Prod.ext
  · exact status
  · rw [reference_bytes]
    bv_decide

end Quic.ExtUnderstood
