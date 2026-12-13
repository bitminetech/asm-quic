import Proofs.QuicDerIntGetReference
import Reference.QuicDerSigGet

namespace Quic.DerSigGet

/-- Evaluate the two INTEGER call results in the order used by the wrapper. -/
def fromIntegerResults (bytes : List UInt8) : Outcome :=
  let rejected : Outcome := ⟨false, none, none⟩
  if bytes.length < 8 ∨ 72 < bytes.length then rejected
  else if bytes[0]? ≠ some 48 ∨ (bytes[1]?.getD 0).toNat ≠ bytes.length - 2 then rejected
  else
    let r := (Quic.DerIntGet.reference bytes bytes.length 2 8 32).2
    match r with
    | some ⟨_, none⟩ | none => rejected
    | some ⟨next, some r⟩ =>
      let s := (Quic.DerIntGet.reference bytes bytes.length next 8 32).2
      match s with
      | some ⟨last, some s⟩ => ⟨last == bytes.length, some r, some s⟩
      | _ => ⟨false, some r, none⟩

theorem integer_results (bytes : List UInt8) : fromIntegerResults bytes = read bytes := by
  rcases bytes with _ | ⟨tag, _ | ⟨len, contents⟩⟩
  · rfl
  · rfl
  · unfold fromIntegerResults read
    let bytes := tag :: len :: contents
    change (if bytes.length < 8 ∨ 72 < bytes.length then _ else _) =
      (if tag = 48 ∧ 8 ≤ bytes.length ∧ bytes.length ≤ 72 ∧ len.toNat = contents.length
        then _ else _)
    by_cases size : 8 ≤ bytes.length ∧ bytes.length ≤ 72
    · have ok : ¬(bytes.length < 8 ∨ 72 < bytes.length) := by omega
      rw [if_neg ok]
      have count : bytes.length = contents.length + 2 := rfl
      have countMinus : (tag :: len :: contents).length - 2 = contents.length := rfl
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, count, countMinus]
      by_cases kind : tag = 48 ∧ len.toNat = contents.length
      · have okKind : ¬(some tag ≠ some 48 ∨ len.toNat ≠ contents.length) := by
          simp [kind.1, kind.2]
        have yes : tag = 48 ∧ 8 ≤ contents.length + 2 ∧ contents.length + 2 ≤ 72 ∧
            len.toNat = contents.length := ⟨kind.1, count ▸ size.1, count ▸ size.2, kind.2⟩
        rw [if_neg okKind, if_pos yes]
        simp only [Quic.DerIntGet.reference, Nat.reduceLT, or_self, if_false, List.take_length]
        have drop2 : bytes.drop 2 = contents := rfl
        rw [drop2]
        cases parsed : Quic.DerIntGet.parse contents with
        | none => rfl
        | some value =>
          obtain ⟨k, r⟩ := value
          have bound := (Quic.DerIntGet.parse_canonical parsed).2.1
          have drop : (tag :: len :: contents).drop (2 + k) = contents.drop k := by
            change List.drop (2 + k) (tag :: len :: contents) = _
            rw [Nat.add_comm, List.drop_succ_cons, List.drop_succ_cons]
          dsimp only
          rw [drop]
          cases second : Quic.DerIntGet.parse (contents.drop k) with
          | none => rfl
          | some value =>
            obtain ⟨j, s⟩ := value
            simp only [Outcome.mk.injEq, and_true]
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq, List.length_drop]
            omega
      · have bad : some tag ≠ some 48 ∨ len.toNat ≠ contents.length := by
          by_cases t : tag = 48
          · exact .inr fun l => kind ⟨t, l⟩
          · exact .inl fun e => t (Option.some.inj e)
        have no : ¬(tag = 48 ∧ 8 ≤ contents.length + 2 ∧ contents.length + 2 ≤ 72 ∧
            len.toNat = contents.length) := fun h => kind ⟨h.1, h.2.2.2⟩
        rw [if_pos bad, if_neg no]
    · have bad : bytes.length < 8 ∨ 72 < bytes.length := by omega
      have impossible : ¬(tag = 48 ∧ 8 ≤ bytes.length ∧ bytes.length ≤ 72 ∧
          len.toNat = contents.length) := fun h => size ⟨h.2.1, h.2.2.1⟩
      rw [if_pos bad, if_neg impossible]

end Quic.DerSigGet
