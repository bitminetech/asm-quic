import Reference.QuicAckFrame

namespace Quic.AckFrame
open EthLib.Networking.Quic

theorem descending_take {prev : Varint} {rs : List Interval} (h : Descending prev rs)
    (n : Nat) : Descending prev (rs.take n) := by
  induction rs generalizing n prev with
  | nil => simpa only [List.take_nil] using h
  | cons r rs ih =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨h.1,h.2.1,ih h.2.2 n⟩

theorem additional_length (prev : Varint) (rs : List Interval) :
    (additional prev rs).length = rs.length := by
  induction rs generalizing prev with
  | nil => rfl
  | cons r rs ih => simp only [additional,List.length_cons,ih]

theorem additional_valid {prev : Varint} {rs : List Interval} (h : Descending prev rs) :
    Frame.ackRangesValid prev.val (additional prev rs) := by
  induction rs generalizing prev with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨bounds,below,tail⟩ := h
    rw [additional,Frame.ackRangesValid]
    simp only [gap,span]
    refine ⟨by omega,?_⟩
    rw [show prev.val - (prev.val - r.high.val - 2) - 2 - (r.high.val - r.low.val) =
      r.low.val by omega]
    exact ih tail

variable {x : Input}

theorem count_bound (h : Valid x) : (fields x).ranges.length ≤ 11 := by
  simp only [fields,additional_length,selected,List.length_take]
  exact Nat.le_trans (Nat.min_le_right _ _) h.count

theorem frame_valid (h : Valid x) : (Frame.Frame.ack (fields x)).Valid := by
  rw [Frame.Frame.Valid]
  refine ⟨Nat.lt_of_le_of_lt (count_bound h) (by decide),?_,?_⟩
  · exact Nat.sub_le _ _
  · have first := h.first
    simp only [fields,span]
    rw [show x.first.high.val - (x.first.high.val - x.first.low.val) = x.first.low.val by omega]
    exact additional_valid (descending_take h.order _)

def countField (h : Valid x) : Varint :=
  ⟨(fields x).ranges.length, Nat.lt_of_le_of_lt (count_bound h) (by decide)⟩

def payload (h : Valid x) :=
  [(2 : UInt8)] ++ Varint.encodeList x.first.high ++ Varint.encodeList (delay x) ++
    Varint.encodeList (countField h) ++ Varint.encodeList (span x.first) ++
    Frame.encodeRanges (fields x).ranges

theorem encoded (h : Valid x) (ok : 40 ≤ room x) : reference x = .ok (payload h) := by
  have count : Wire.checkedVarint (fields x).ranges.length = .ok (countField h) := by
    have lt : (fields x).ranges.length < 2^62 := (countField h).isLt
    rw [Wire.checkedVarint,dif_pos lt]
    rfl
  have valid := frame_valid h
  rw [reference,if_neg (by omega),Frame.encodeList]
  have good : Frame.validate (.ack (fields x)) = .ok () := by
    rw [Frame.validate,if_pos valid]
  simp only [good,Frame.encodeBodyList,count]
  change Except.ok ((2 : UInt8) :: (Varint.encodeList x.first.high ++
    Varint.encodeList (delay x) ++ Varint.encodeList (countField h) ++
    Varint.encodeList (span x.first) ++ Frame.encodeRanges (fields x).ranges ++ [])) = _
  rw [List.append_nil]
  simp only [payload,List.append_assoc,List.cons_append,List.nil_append]

end Quic.AckFrame
