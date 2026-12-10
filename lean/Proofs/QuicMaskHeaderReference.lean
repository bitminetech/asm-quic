import Requirements.QuicMaskHeader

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

private theorem longForm (state : BitVec 64) :
    (⟨BitVec.setWidth 8 state⟩ : UInt8) &&& 128 = 0 ↔ state[7] = false := by
  rw [← UInt8.toBitVec_inj]
  change (BitVec.setWidth 8 state &&& 128#8) = 0#8 ↔ state[7] = false
  constructor
  · intro h
    have lane := congrArg (fun word : BitVec 8 => word.getLsbD 7) h
    simpa +decide [BitVec.getLsbD_ofNat] using lane
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    repeat'
      rw [Nat.forall_lt_succ_right]
      constructor
    all_goals simp +decide [BitVec.getLsbD_ofNat, h]

theorem reference_eq_packedMask (state width mask : BitVec 64) (valid : ValidWidth width) :
    referenceWord state width mask = packedMask state width mask := by
  rcases valid with h | h | h | h <;> subst width <;>
    simp +decide [referenceWord, maskedBytes, widthOfWord, Pinned.applyMask, Pinned.maskByte,
      maskBytes, bytes, lane, List.range, List.range.loop, List.mapIdx, List.mapIdx.go, byteArrayGet,
      packedMask] <;>
    apply BitVec.eq_of_getLsbD_eq
  all_goals
    repeat'
      rw [Nat.forall_lt_succ_right]
      constructor
  all_goals simp +decide [BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, longForm]
  all_goals split <;> simp_all

end Quic.MaskHeader
