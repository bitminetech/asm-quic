import Reference.QuicDerSigGet
import Proofs.QuicDerIntGetReference

namespace Quic.DerSigGet

open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl)
open EthLib.Serialization.Der (decodeEcdsaScalars encodeEcdsaSignature)

private theorem ofBE_zeros (n : Nat) (xs : List UInt8) :
    ofBE (List.replicate n 0 ++ xs) = ofBE xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ofBE_eq_foldl, List.foldl_cons,
      UInt8.toNat_zero, Nat.mul_zero, Nat.zero_add, ← ofBE_eq_foldl, ih]

private theorem parseWire {bytes magnitude : List UInt8} {used : Nat}
    (ok : Quic.DerIntGet.parse bytes = some (used, magnitude)) :
    ∃ (len : UInt8) (contents tail : List UInt8),
      bytes = 2 :: len :: (contents ++ tail) ∧ contents.length = len.toNat ∧
      used = len.toNat + 2 ∧ ofBE magnitude = ofBE contents := by
  rcases bytes with _ | ⟨tag, _ | ⟨len, rest⟩⟩
  · simp [Quic.DerIntGet.parse] at ok
  · simp [Quic.DerIntGet.parse] at ok
  · simp only [Quic.DerIntGet.parse] at ok
    cases h : rest.take len.toNat with
    | nil => simp [h] at ok
    | cons lead contents =>
      rw [h] at ok
      simp only at ok
      split at ok
      · contradiction
      next pass =>
        have t : tag = 2 := Classical.byContradiction fun n => pass (.inl n)
        have enough : len.toNat ≤ rest.length := by omega
        have plen : (lead :: contents).length = len.toNat := by
          rw [← h, List.length_take, Nat.min_eq_left enough]
        have prest := List.take_append_drop len.toNat rest
        rw [h] at prest
        refine ⟨len, lead :: contents, rest.drop len.toNat, ?_, plen, ?_⟩
        · rw [t, prest]
        · split at ok
          next z =>
            subst lead
            cases contents with
            | nil => simp at ok
            | cons lead contents =>
              simp only at ok
              split at ok
              · contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at ok
              rcases ok with ⟨rfl, rfl⟩
              rw [ofBE_zeros]
              simp [ofBE_eq_foldl, List.foldl_cons]
          · split at ok
            · contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at ok
            rcases ok with ⟨rfl, rfl⟩
            simp only [true_and, ofBE_zeros]

theorem accepted_agrees {bytes r s : List UInt8} (h : read bytes = ⟨true, some r, some s⟩) :
    ethlibDecode bytes = some (ofBE r, ofBE s) := by
  rcases bytes with _ | ⟨tag, _ | ⟨len, payload⟩⟩
  · simp [read] at h
  · simp [read] at h
  · simp only [read] at h
    split at h
    next header =>
      rcases header with ⟨rfl, lower, upper, size⟩
      split at h
      · simp at h
      next k r' first =>
        split at h
        · simp at h
        next l s' second =>
          have hh : l = (payload.drop k).length ∧ r' = r ∧ s' = s := by
            simpa using h
          obtain ⟨fullyRead, matchR, matchS⟩ := hh
          subst r
          subst s
          obtain ⟨lr, cr, tail, shapeR, sizeR, usedR, valueR⟩ := parseWire first
          obtain ⟨ls, cs, extra, shapeS, sizeS, usedS, valueS⟩ := parseWire second
          have rem : payload.drop k = tail := by
            rw [shapeR, usedR, List.drop_succ_cons, List.drop_succ_cons,
              ← sizeR, List.drop_left]
          have endOfSecond : extra = [] := by
            rw [shapeS, List.length_cons, List.length_cons, List.length_append] at fullyRead
            exact List.length_eq_zero_iff.mp (by omega)
          subst extra
          simp only [List.append_nil] at shapeS
          have both : payload = 2 :: lr :: (cr ++ (2 :: ls :: cs)) := by
            rw [shapeR, ← rem, shapeS]
          have ecr := Quic.DerIntGet.parse_canonical first
          have ecs := Quic.DerIntGet.parse_canonical second
          unfold Quic.DerIntGet.CanonicalPrefix at ecr ecs
          obtain ⟨_, _, rp, ru, rer⟩ := ecr
          obtain ⟨_, _, sp, su, res⟩ := ecs
          have cR : EthLib.Serialization.Der.ecdsaInteger (ofBE r') = 2 :: lr :: cr := by
            change Quic.DerIntPut.reference r' = _
            rw [← rer, shapeR, usedR, List.take_succ_cons, List.take_succ_cons,
              ← sizeR, List.take_left]
          have cS : EthLib.Serialization.Der.ecdsaInteger (ofBE s') = 2 :: ls :: cs := by
            change Quic.DerIntPut.reference s' = _
            rw [← res, fullyRead, List.take_length, shapeS]
          have recon : encodeEcdsaSignature (ofBE r') (ofBE s') =
              ⟨(48 :: len :: payload).toArray⟩ := by
            have lenEq : len = UInt8.ofNat payload.length := by
              rw [← size, UInt8.ofNat_toNat]
            have concat : (2 :: lr :: cr) ++ (2 :: ls :: cs) = payload := by
              rw [both]
              rfl
            unfold encodeEcdsaSignature
            simp only [cR, cS, concat]
            rw [← lenEq]
            rfl
          have restDrop : (cr ++ 2 :: ls :: cs).drop lr.toNat = 2 :: ls :: cs := by
            rw [← sizeR, List.drop_left]
          have partTake : (cr ++ 2 :: ls :: cs).take lr.toNat = cr := by
            rw [← sizeR, List.take_left]
          have totalEq : len.toNat = cr.length + (cs.length + 1 + 1) + 2 := by
            rw [both] at size
            simpa only [List.length_cons, List.length_append] using size
          have ru' : ofBE r' < 2 ^ 256 := ru
          have su' : ofBE s' < 2 ^ 256 := su
          rw [both] at recon ⊢
          simp [ethlibDecode, decodeEcdsaScalars, ByteArray.size, totalEq, restDrop,
            partTake, sizeS, ← valueR, ← valueS, rp, ru', sp, su', recon]
    · simp at h

end Quic.DerSigGet
