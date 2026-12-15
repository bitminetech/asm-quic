import Requirements.QuicV2

namespace Quic.V2
open EthLib.Networking.Quic (Varint)

private theorem tail_bound (head : UInt8) :
    Varint.tailLength (Varint.selector head) ≤ 7 := by
  have bound := (Varint.selector head).isLt
  have choices : (Varint.selector head).val = 0 ∨ (Varint.selector head).val = 1 ∨
      (Varint.selector head).val = 2 ∨ (Varint.selector head).val = 3 := by omega
  rcases choices with h | h | h | h <;> simp [Varint.tailLength, h]

private theorem decode_cons (head : UInt8) (rest : List UInt8) :
    Vget.reference (head :: rest) =
      let n := Varint.tailLength (Varint.selector head)
      if n ≤ rest.length then
        .ok (n + 1, Varint.valueOf head (rest.take n), rest.drop n)
      else .error 2 := by
  dsimp only
  let n := Varint.tailLength (Varint.selector head)
  have hf : (rest.take n).length = n ↔ n ≤ rest.length := by
    rw [List.length_take]
    omega
  unfold Vget.reference Varint.decodeList
  dsimp only
  by_cases fits : n ≤ rest.length
  · have hsize : (head :: rest).length - (rest.drop n).length = n + 1 := by
      simp only [List.length_cons, List.length_drop]
      omega
    rw [dif_pos (hf.mpr fits), if_pos fits]
    dsimp [n] at hsize
    simp only [List.length_cons, hsize]
  · rw [dif_neg (fun h => fits (hf.mp h)), if_neg fits]

/-- A staging buffer of at least eight bytes preserves one decoder's result.
Its returned suffix contains exactly the available bytes in the staged prefix. -/
theorem vget_prefix (wire : List UInt8) (limit : Nat) (hlimit : 8 ≤ limit) :
    Vget.reference (wire.take limit) =
      (Vget.reference wire).map (fun (width, value, rest) => (width, value, rest.take (limit - width))) := by
  cases wire with
  | nil => simp [List.take_nil, Vget.reference, Varint.decodeList, Except.map]
  | cons head rest =>
    have htail := tail_bound head
    have hpositive : limit = (limit - 1) + 1 := by omega
    conv => lhs; rw [hpositive]
    rw [List.take_succ_cons, decode_cons, decode_cons]
    let n := Varint.tailLength (Varint.selector head)
    change (if n ≤ (rest.take (limit - 1)).length then
        Except.ok (n+1, Varint.valueOf head ((rest.take (limit-1)).take n), (rest.take (limit-1)).drop n)
      else Except.error (2 : UInt64)) =
      (if n ≤ rest.length then
        Except.ok (n+1, Varint.valueOf head (rest.take n), rest.drop n)
      else Except.error (2 : UInt64)).map _
    by_cases hfits : n ≤ rest.length
    · have bound : n ≤ limit - 1 := by dsimp [n]; omega
      have fitsPrefix : n ≤ (rest.take (limit - 1)).length := by
        rw [List.length_take]
        omega
      rw [if_pos fitsPrefix, if_pos hfits]
      simp only [Except.map, List.take_take, Nat.min_eq_left bound, List.drop_take]
      rw [show limit - 1 - n = limit - (n + 1) by omega]
    · have tooShort : ¬ n ≤ (rest.take (limit - 1)).length := by
        rw [List.length_take]
        omega
      rw [if_neg tooShort, if_neg hfits]
      rfl

/-- Each successful first call uses at most eight input bytes. -/
theorem first_width (wire : List UInt8) (width value : Nat) (rest : List UInt8)
    (h : Vget.reference wire = .ok (width, value, rest)) :
    1 ≤ width ∧ width ≤ wire.length ∧ width ≤ 8 ∧ rest = wire.drop width := by
  cases wire with
  | nil => simp [Vget.reference, Varint.decodeList] at h
  | cons head tail =>
    have bound := tail_bound head
    rw [decode_cons] at h
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨widthEq, _, restEq⟩ := h
      subst width
      subst rest
      simp only [List.length_cons, List.drop_succ_cons]
      exact ⟨by omega, by omega, by omega, trivial⟩
    · contradiction

/-- The pair's temporary up-to-eight-byte suffix copy cannot change either
result field or any of the empty/truncated status cases. -/
theorem staged_eq_reference (wire : List UInt8) : staged wire = result wire := by
  unfold staged result reference
  cases decode : Vget.reference wire with
  | error _ => rfl
  | ok fields =>
    obtain ⟨used, value, rest⟩ := fields
    simp only [bind, Except.bind]
    rw [vget_prefix rest 8 (by decide)]
    cases Vget.reference rest <;> rfl

/-- A capped aligned frame prefix preserves the full pair's observable result. -/
theorem frame_eq_reference (wire : List UInt8) : atFrameCursor wire = result wire := by
  unfold atFrameCursor staged result reference
  cases first : Vget.reference wire with
  | error code =>
    rw [vget_prefix wire 16 (by decide), first]
    rfl
  | ok fields =>
    obtain ⟨used, value, rest⟩ := fields
    have bound := (first_width wire used value rest first).2.2.1
    have enough : 8 ≤ 16 - used := by omega
    have clipped : min 8 (16 - used) = 8 := Nat.min_eq_left enough
    rw [vget_prefix wire 16 (by decide), first]
    simp only [Except.map, bind, Except.bind]
    rw [List.take_take, clipped, vget_prefix rest 8 (by decide)]
    cases Vget.reference rest <;> rfl

/-- A failed staged decode preserves every caller-provided output field. -/
theorem publish_rollback (wire : List UInt8) (previous : Output) (status : UInt64)
    (h : result wire = .error status) :
    publish staged wire previous = (status, previous) := by
  simp only [publish, staged_eq_reference, h]

/-- A successful pair describes a bounded prefix of the accessible inputs. -/
theorem result_width (wire : List UInt8) (used first second : Nat)
    (h : result wire = .ok (used, first, second)) :
    2 ≤ used ∧ used ≤ 16 ∧ used ≤ wire.length := by
  unfold result reference at h
  cases hfirst : Vget.reference wire with
  | error code => simp [hfirst, bind, Except.bind, Except.map] at h
  | ok j =>
    obtain ⟨width, value, suffix⟩ := j
    have ⟨pos, fits, max, tail⟩ := first_width wire width value suffix hfirst
    cases hsecond : Vget.reference suffix with
    | error code => simp [hfirst, hsecond, bind, Except.bind, Except.map] at h
    | ok k =>
      obtain ⟨width', value', suffix'⟩ := k
      have ⟨pos', fits', max', _⟩ := first_width suffix width' value' suffix' hsecond
      have remaining : suffix.length = wire.length - width := by simp [tail]
      simp [hfirst, hsecond, bind, Except.bind, pure, Except.pure, Except.map] at h
      omega

#print axioms publish_rollback
#print axioms result_width
#print axioms staged_eq_reference
#print axioms frame_eq_reference


theorem one_fits (wire : List UInt8) (enough : 8 ≤ wire.length) :
    ∃ w v rest, Vget.reference wire = .ok (w,v,rest) := by
  cases wire with
  | nil => contradiction
  | cons x xs =>
    have h := tail_bound x
    simp only [List.length_cons] at enough
    rw [decode_cons,if_pos (by omega)]
    exact ⟨_,_,_,rfl⟩

theorem both_fit (wire : List UInt8) (enough : 16 ≤ wire.length) :
    ∃ fields, result wire = .ok fields := by
  obtain ⟨w,v,rest,h⟩ := one_fits wire (by omega)
  have width := first_width _ _ _ _ h
  have len : 8 ≤ rest.length := by rw [width.2.2.2,List.length_drop]; omega
  obtain ⟨w',v',tail,g⟩ := one_fits rest len
  refine ⟨(w+w',v,v'),?_⟩
  simp [result,reference,h,bind,Except.bind,g,Except.map,pure,Except.pure]

end Quic.V2
