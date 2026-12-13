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

private theorem fitScalar {bytes : List UInt8}
    (positive : 0 < ofBE bytes) (width : ofBE bytes < 2 ^ 256) :
    ∃ (b : UInt8) (tail : List UInt8), b ≠ 0 ∧ tail.length < 32 ∧
      ofBE (List.replicate (31 - tail.length) 0 ++ b :: tail) = ofBE bytes := by
  induction bytes with
  | nil => cases positive
  | cons b tail ih =>
    by_cases z : b = 0
    · subst b
      have e : ofBE (0 :: tail) = ofBE tail := ofBE_zeros 1 tail
      rw [e] at positive width ⊢
      exact ih positive width
    · refine ⟨b, tail, z, ?_, ofBE_zeros _ _⟩
      have hn : 1 ≤ b.toNat := by
        exact Nat.pos_of_ne_zero (fun h => z (UInt8.toNat.inj h))
      have lead := Nat.mul_le_mul_left (256 ^ tail.length) hn
      rw [ofBE_eq_foldl, List.foldl_cons, EthLib.Base.ByteOrder.foldl_ofBE] at width
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at lead width
      apply Classical.byContradiction
      intro h
      have bound : 256 ^ 32 ≤ 256 ^ tail.length :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      change 256 ^ tail.length * b.toNat + ofBE tail < 256 ^ 32 at width
      omega

private theorem parse_kept (b : UInt8) (tail more : List UInt8)
    (nonzero : b ≠ 0) (width : tail.length < 32) :
    let encoding := Quic.DerIntPut.encodeKept b tail
    let magnitude := List.replicate (31 - tail.length) 0 ++ b :: tail
    Quic.DerIntGet.parse (encoding ++ more) = some (encoding.length, magnitude) := by
  let contents := if 128 ≤ b.toNat then 0 :: b :: tail else b :: tail
  let n := contents.length
  have hn : n < 256 := by
    dsimp [n, contents]
    split <;> simp only [List.length_cons] <;> omega
  have len : (UInt8.ofNat n).toNat = n := by
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
  have take : (contents ++ more).take n = contents := List.take_left
  have enough : ¬(contents ++ more).length < n := by
    change ¬(contents ++ more).length < contents.length
    simp
  change Quic.DerIntGet.parse (2 :: UInt8.ofNat n :: (contents ++ more)) =
    some (n + 2, _)
  unfold Quic.DerIntGet.parse
  simp only [len, take]
  by_cases wide : 128 ≤ b.toNat
  · have hc : contents = 0 :: b :: tail := if_pos wide
    have hlen : n = tail.length + 2 := by simp [n, hc]
    have okWidth : ¬33 < n := by omega
    have noSmall : ¬b.toNat < 128 := by omega
    have padding : 33 - n = 31 - tail.length := by omega
    simp [hc, okWidth, noSmall, padding]
    omega
  · have hc : contents = b :: tail := if_neg wide
    have hlen : n = tail.length + 1 := by simp [n, hc]
    have okWidth : ¬33 < n := by omega
    have okWidth' : ¬32 < n := by omega
    have padding : 32 - n = 31 - tail.length := by omega
    simp [hc, okWidth, okWidth', wide, nonzero, padding]
    omega

private theorem canonicalPair (r s : UInt8) (rs ss : List UInt8)
    (rnz : r ≠ 0) (snz : s ≠ 0) (rwidth : rs.length < 32) (swidth : ss.length < 32) :
    let rm := List.replicate (31 - rs.length) 0 ++ r :: rs
    let sm := List.replicate (31 - ss.length) 0 ++ s :: ss
    read (encodeEcdsaSignature (ofBE rm) (ofBE sm)).data.toList = ⟨true, some rm, some sm⟩ := by
  dsimp only
  let rm := List.replicate (31 - rs.length) 0 ++ r :: rs
  let sm := List.replicate (31 - ss.length) 0 ++ s :: ss
  have rmLen : rm.length = 32 := by simp [rm]; omega
  have smLen : sm.length = 32 := by simp [sm]; omega
  let rEnc := Quic.DerIntPut.encodeKept r rs
  let sEnc := Quic.DerIntPut.encodeKept s ss
  have er : EthLib.Serialization.Der.ecdsaInteger (ofBE rm) = rEnc :=
    Quic.DerIntPut.reference_eq_kept _ _ _ rmLen (.inl rnz)
  have es : EthLib.Serialization.Der.ecdsaInteger (ofBE sm) = sEnc :=
    Quic.DerIntPut.reference_eq_kept _ _ _ smLen (.inl snz)
  have bounds (b : UInt8) (tail : List UInt8) (w : tail.length < 32) :
      3 ≤ (Quic.DerIntPut.encodeKept b tail).length ∧
        (Quic.DerIntPut.encodeKept b tail).length ≤ 35 := by
    unfold Quic.DerIntPut.encodeKept
    simp only [List.length_append, List.length_cons, List.length_nil]
    split <;> simp only [List.length_cons] <;> omega
  have hr : 3 ≤ rEnc.length ∧ rEnc.length ≤ 35 := bounds r rs rwidth
  have hs : 3 ≤ sEnc.length ∧ sEnc.length ≤ 35 := bounds s ss swidth
  let n := (rEnc ++ sEnc).length
  have lengthEq : (UInt8.ofNat n).toNat = (rEnc ++ sEnc).length := by
    have bound : n < 256 := by simp [n]; omega
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt bound]
    rfl
  have inside : 8 ≤ (48 :: UInt8.ofNat n :: (rEnc ++ sEnc)).length ∧
      (48 :: UInt8.ofNat n :: (rEnc ++ sEnc)).length ≤ 72 := by
    simp only [List.length_append, List.length_cons]
    omega
  have rp : Quic.DerIntGet.parse (rEnc ++ sEnc) = some (rEnc.length, rm) :=
    parse_kept r rs sEnc rnz rwidth
  have sp : Quic.DerIntGet.parse sEnc = some (sEnc.length, sm) := by
    simpa using parse_kept s ss [] snz swidth
  change read (encodeEcdsaSignature (ofBE rm) (ofBE sm)).data.toList = _
  rw [encodeEcdsaSignature, er, es]
  change read (48 :: UInt8.ofNat n :: (rEnc ++ sEnc)) = ⟨true, some rm, some sm⟩
  unfold read
  simp only [lengthEq, inside.1, inside.2, true_and, if_true, rp, List.drop_left, sp, beq_self_eq_true]

private theorem decodeCanonical {bytes : List UInt8} {r s : Nat}
    (h : ethlibDecode bytes = some (r, s)) :
    ∃ rs ss : List UInt8, r = ofBE rs ∧ s = ofBE ss ∧ 0 < r ∧ r < 2 ^ 256 ∧
      0 < s ∧ s < 2 ^ 256 ∧ encodeEcdsaSignature r s = ⟨bytes.toArray⟩ := by
  unfold ethlibDecode decodeEcdsaScalars at h
  generalize hh : (ByteArray.mk bytes.toArray).data.toList = encoded at h
  split at h
  next =>
    split at h
    · contradiction
    split at h
    next =>
      split at h
      · contradiction
      dsimp only at h
      split at h
      next good =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨_, _, rfl, rfl, good⟩
      · contradiction
    · contradiction
  · contradiction

theorem ethlib_accepted {bytes : List UInt8} {r s : Nat}
    (h : ethlibDecode bytes = some (r, s)) :
    ∃ rBytes sBytes : List UInt8,
      read bytes = ⟨true, some rBytes, some sBytes⟩ ∧
      ofBE rBytes = r ∧ ofBE sBytes = s := by
  obtain ⟨rs, ss, rv, sv, rp, rw, sp, sw, encoding⟩ := decodeCanonical h
  obtain ⟨rHead, rTail, hr, wr, vr⟩ := fitScalar (rv ▸ rp) (rv ▸ rw)
  obtain ⟨sHead, sTail, hs, ws, vs⟩ := fitScalar (sv ▸ sp) (sv ▸ sw)
  have accepted := canonicalPair rHead sHead rTail sTail hr hs wr ws
  dsimp only at accepted
  rw [vr, vs, ← rv, ← sv, encoding] at accepted
  exact ⟨_, _, accepted, vr.trans rv.symm, vs.trans sv.symm⟩

end Quic.DerSigGet
