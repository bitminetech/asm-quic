import Reference.QuicTPRead

namespace Quic.TPRead
open EthLib.Networking.Quic

theorem consumed {wire rest : Wire} {v : Varint}
    (h : (Varint.decodeList wire).toOption = some (v, rest)) :
    rest.length + 1 ≤ wire.length := by
  cases wire with
  | nil => contradiction
  | cons b xs =>
    rw [Varint.decodeList] at h
    split at h
    · simp [Except.toOption] at h
      obtain ⟨_,rfl⟩ := h
      simp
    · contradiction

theorem field_bound {wire value rest : Wire} {id : Nat}
    (h : field wire = some (id,value,rest)) :
    rest.length + value.length + 2 ≤ wire.length := by
  unfold field at h
  cases first : (Varint.decodeList wire).toOption with
  | none => simp [first] at h
  | some a =>
    obtain ⟨tag,xs⟩ := a
    have h₁ := consumed first
    cases second : (Varint.decodeList xs).toOption with
    | none => simp [first,second] at h
    | some a =>
      obtain ⟨n,body⟩ := a
      have h₂ := consumed second
      simp [first,second,guard] at h
      split at h
      · simp at h
        obtain ⟨_,rfl,rfl⟩ := h
        simp only [List.length_drop, List.length_take]
        omega
      · contradiction

theorem enough (c : Context) (wire : Wire) (p : Pending) (n m : Nat)
    (hn : wire.length / 2 ≤ n) (hm : wire.length / 2 ≤ m) :
    parse c n p wire = parse c m p wire := by
  induction n generalizing m wire p with
  | zero =>
    cases wire with
    | nil => simp [parse]
    | cons b xs =>
      cases m with
      | zero => rfl
      | succ m =>
        cases h : field (b :: xs) with
        | none => simp [parse,h]
        | some a =>
          obtain ⟨id, value, rest⟩ := a
          have bound := field_bound h
          omega
  | succ n ih =>
    cases wire with
    | nil => simp [parse]
    | cons b xs =>
      cases h : field (b :: xs) with
      | none => cases m <;> simp [parse,h]
      | some a =>
        obtain ⟨id, value, rest⟩ := a
        have bound := field_bound h
        cases m with
        | zero => omega
        | succ m =>
          cases step : accept c p id value with
          | none => simp [parse,h,step]
          | some q =>
            simpa [parse,h,step] using ih rest q m (by omega) (by omega)

theorem rollback (c : Context) (s : State) (wire : Wire)
    (h : (reference c s wire).1 ≠ 0) :
    reference c s wire = (8,s) := by
  unfold reference at *
  split <;> simp_all

theorem tx_max (c : Context) (s : State) (wire : Wire)
    (h : (reference c s wire).1 = 0) :
    (reference c s wire).2.txMax = max s.txMax (reference c s wire).2.limits.maxData := by
  unfold reference at *
  split <;> simp_all [commit]

end Quic.TPRead
