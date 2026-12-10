import Requirements.QuicMaskHeader
import Std.Tactic.BVDecide

namespace Quic.MaskHeader

def packedMask (state width mask : BitVec 64) : BitVec 64 :=
  let pnMask := (((1 : BitVec 64) <<< (width <<< (3 : Nat))) - 1) <<< (8 : Nat)
  let firstMask := (((state >>> (3 : Nat)) &&& 16) ^^^ 31)
  state ^^^ (mask &&& (pnMask ||| firstMask))

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem byteArrayGet (a : Array UInt8) (i : Nat) :
    (⟨a⟩ : ByteArray)[i]! = a[i]! := by
  simp only [getElem!_def, getElem?_def]
  rfl

theorem reference_eq_packedMask (state width mask : BitVec 64) (valid : ValidWidth width) :
    referenceWord state width mask = packedMask state width mask := by
  rcases valid with h | h | h | h <;> subst width <;>
    simp +decide [referenceWord, maskedBytes, widthOfWord, Pinned.applyMask, Pinned.maskByte,
      maskBytes, bytes, lane, List.range, List.range.loop, List.mapIdx, List.mapIdx.go, byteArrayGet,
      packedMask] <;>
    bv_decide

end Quic.MaskHeader
