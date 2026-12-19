import Proofs.QuicTPReadHeader

namespace Quic.TPRead

open EthLib.Networking.Quic (Varint)
variable {x y xs ys body : Wire} {id n : Varint}

theorem decoded_field (tag : (Varint.decodeList x).toOption = some (id,xs))
    (len : (Varint.decodeList xs).toOption = some (n,body)) :
    field x = if n.val ≤ body.length then some (id.val,body.take n.val,body.drop n.val) else none := by
  have tag' : advance x = some (id.val,xs) := by rw [advance_eq,tag];rfl
  have len' : advance xs = some (n.val,body) := by rw [advance_eq,len];rfl
  rw [← readField_eq,readField,tag']
  simp [len',guard]
  split <;> rfl

theorem oversized_field (tag : (Varint.decodeList x).toOption = some (id,xs))
    (len : (Varint.decodeList xs).toOption = some (n,body))
    (over : body.length < n.val) : x ≠ [] ∧ field x = none := by
  have := consumed tag
  exact ⟨by intro e;rw [e] at this;simp at this,
    (decoded_field tag len).trans (if_neg (Nat.not_le.mpr over))⟩

theorem PublicWire.absent {c d : Context} (pub : PublicWire c d x y)
    (bad : field x = none) : field y = none := by
  cases pub with
  | stop _ _ right => exact right
  | next _ left _ _ _ _ => rw [bad] at left;contradiction

/-- A valid length selector and enough header bytes imply that both lengths
    decode. On rejection their numeric values may differ. -/
theorem PublicWire.oversized {c d : Context} (pub : PublicWire c d x y)
    (tag : (Varint.decodeList x).toOption = some (id,xs))
    (len : (Varint.decodeList xs).toOption = some (n,body))
    (over : body.length < n.val) :
    ∃ ys k rest, (Varint.decodeList y).toOption = some (id,ys) ∧
      (Varint.decodeList ys).toOption = some (k,rest) ∧ rest.length < k.val := by
  obtain ⟨ys,right,span,_,wid⟩ := length_args pub tag
  cases decoded : (Varint.decodeList ys).toOption with
  | none =>
    have bad := (decode_missing ys).mp decoded
    rw [← List.length_eq_zero_iff,← span,← wid,List.length_eq_zero_iff] at bad
    have missing := (decode_missing xs).mpr bad
    rw [len] at missing
    contradiction
  | some result =>
    obtain ⟨k,rest⟩ := result
    have bad := pub.absent (oversized_field tag len over).2
    rw [decoded_field right decoded] at bad
    refine ⟨ys,k,rest,right,decoded,?_⟩
    split at bad
    · contradiction
    · omega

theorem overrunPair (c d : Context) :
    PublicWire c d [15,2,0] [15,63,255] ∧
    field [15,2,0] = none ∧ field [15,63,255] = none := by
  exact ⟨.stop rfl rfl rfl,rfl,rfl⟩

end Quic.TPRead
