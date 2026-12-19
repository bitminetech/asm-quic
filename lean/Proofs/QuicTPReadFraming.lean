import Proofs.QuicTPReadOversize

namespace Quic.TPRead
open EthLib.Networking.Quic (Varint)

/-- Exhaustive split at a field boundary. The empty case reaches the
    mandatory-ID checks. Each of the other failure cases rejects immediately. -/
theorem framing_cases (wire : Wire) (absent : field wire = none) :
    wire = [] ∨ TruncatedID wire ∨
    (∃ id xs, (Varint.decodeList wire).toOption = some (id,xs) ∧
      (Varint.decodeList xs).toOption = none) ∨
    ∃ id xs n body, (Varint.decodeList wire).toOption = some (id,xs) ∧
      (Varint.decodeList xs).toOption = some (n,body) ∧ body.length < n.val := by
  by_cases empty : wire = []
  · exact .inl empty
  right
  cases t : (Varint.decodeList wire).toOption with
  | none => exact .inl ⟨empty,t⟩
  | some pair =>
    obtain ⟨id,xs⟩ := pair
    right
    cases l : (Varint.decodeList xs).toOption with
    | none => exact .inl ⟨id,xs,rfl,l⟩
    | some pair =>
      obtain ⟨n,body⟩ := pair
      rw [decoded_field t l] at absent
      refine .inr ⟨id,xs,n,body,rfl,l,?_⟩
      split at absent
      · contradiction
      · omega

theorem field_parts {wire value rest : Wire} {key : Nat}
    (ok : field wire = some (key,value,rest)) :
    ∃ id xs n body, (Varint.decodeList wire).toOption = some (id,xs) ∧
      (Varint.decodeList xs).toOption = some (n,body) ∧ n.val ≤ body.length ∧
      id.val = key ∧ n.val = value.length ∧ body.take n.val = value ∧ body.drop n.val = rest := by
  cases t : (Varint.decodeList wire).toOption with
  | none => simp [field,t] at ok
  | some pair =>
    obtain ⟨id,xs⟩ := pair
    cases l : (Varint.decodeList xs).toOption with
    | none => simp [field,t,l] at ok
    | some pair =>
      obtain ⟨n,body⟩ := pair
      rw [decoded_field t l] at ok
      split at ok
      · rename_i fit
        cases ok
        exact ⟨id,xs,n,body,rfl,l,fit,rfl,by rw [List.length_take,Nat.min_eq_left fit],rfl,rfl⟩
      · contradiction

end Quic.TPRead
