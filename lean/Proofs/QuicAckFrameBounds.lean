import Proofs.QuicAckFrameCodec

namespace Quic.AckFrame
open EthLib.Networking.Quic

theorem encoding_size (v : Varint) :
    (Varint.encodeList v).length = if v.val < 64 then 1 else
      if v.val < 16384 then 2 else if v.val < 1073741824 then 4 else 8 := by
  simp only [Varint.encodeList, Varint.encodeWithList, List.length_cons, Vector.length_toList]
  unfold Varint.minWidth
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem length_le (v : Varint) : (Varint.encodeList v).length ≤ 8 := by
  rw [encoding_size]
  repeat
    first | decide | split

theorem pairs_size (rs : List Frame.AckRange) : (Frame.encodeRanges rs).length ≤ 16 * rs.length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons a rs ih =>
    obtain ⟨u,v⟩ := a
    simp only [Frame.encodeRanges, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := length_le u
    have := length_le v
    omega

variable {x : Input}

theorem delay_size (x : Input) : (Varint.encodeList (delay x)).length ≤ 4 := by
  have lt : (delay x).val < 1073741824 := by
    simp only [delay]
    split <;> omega
  rw [encoding_size, if_pos lt]
  repeat
    first | decide | split

theorem payload_size (h : Valid x) :
    (payload h).length ≤ 22 + 16 * (selected x).length := by
  have small : (countField h).val < 64 := Nat.lt_of_le_of_lt (count_bound h) (by decide)
  have one : (Varint.encodeList (countField h)).length = 1 := by
    rw [encoding_size,if_pos small]
  have pairs := pairs_size (fields x).ranges
  have eq : (fields x).ranges.length = (selected x).length := additional_length _ _
  have := length_le x.first.high
  have := delay_size x
  have := length_le (span x.first)
  simp only [payload,List.length_append,List.length_cons,List.length_nil]
  omega

theorem payload_fits (h : Valid x) (ok : 40 ≤ room x) :
    0 < (payload h).length ∧ (payload h).length ≤ 198 ∧ x.start + (payload h).length ≤ 1184 := by
  have size := payload_size h
  simp only [selected,List.length_take,room] at size
  have := h.count
  unfold room at ok
  refine ⟨?_,by omega,by omega⟩
  simp only [payload,List.length_append,List.length_cons,List.length_nil]
  omega

end Quic.AckFrame
