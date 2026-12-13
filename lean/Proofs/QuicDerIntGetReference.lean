import Requirements.QuicDerIntGet
import Proofs.QuicDerIntPutReference

namespace Quic.DerIntGet

open EthLib.Base.ByteOrder

private theorem positiveValue (k : Nat) (b : UInt8) (bs : List UInt8) (hb : b ≠ 0) :
    0 < ofBE (List.replicate k 0 ++ b :: bs) := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [ofBE_eq_foldl, List.foldl_cons, foldl_ofBE]
    have hb' : 0 < b.toNat := by
      exact Nat.pos_of_ne_zero (fun h => hb (UInt8.toNat.inj h))
    have hp : 0 < (256 : Nat) ^ bs.length := Nat.pow_pos (by decide)
    have hmul := Nat.mul_pos hp hb'
    simp only [Nat.mul_zero, Nat.zero_add]
    omega
  | succ k ih =>
    simpa only [List.replicate_succ, List.cons_append, ofBE_eq_foldl, List.foldl_cons,
      UInt8.toNat_zero, Nat.mul_zero, Nat.zero_add] using ih

private theorem keptAgreement (b : UInt8) (bs trailing : List UInt8) (k : Nat)
    (hb : b ≠ 0) (hwidth : k + 1 + bs.length = 32) :
    let magnitude := List.replicate k 0 ++ b :: bs
    let encoding := Quic.DerIntPut.encodeKept b bs
    CanonicalPrefix (encoding ++ trailing) magnitude encoding.length := by
  dsimp only
  have hlen : (List.replicate k 0 ++ b :: bs).length = 32 := by
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  refine ⟨hlen, by simp, positiveValue k b bs hb, ?_, ?_⟩
  · rw [← hlen]
    exact ofBE_lt _
  · rw [Quic.DerIntPut.reference_eq_kept k b bs hlen (.inl hb)]
    simp

theorem parse_canonical {suffix magnitude : List UInt8} {used : Nat}
    (h : parse suffix = some (used, magnitude)) :
    CanonicalPrefix suffix magnitude used := by
  cases suffix with
  | nil => simp [parse] at h
  | cons tag suffix =>
    cases suffix with
    | nil => simp [parse] at h
    | cons len rest =>
      simp only [parse] at h
      generalize hx : rest.take len.toNat = contents at h
      cases contents with
      | nil => simp at h
      | cons lead tail =>
        simp only at h
        split at h
        · contradiction
        next hbad =>
          have ht : tag = 2 := Classical.byContradiction fun hn => hbad (.inl hn)
          subst tag
          have hrest : len.toNat ≤ rest.length := by omega
          have hwidth : len.toNat ≤ 33 := by omega
          have hsign : lead.toNat < 128 := by omega
          have hsplit : (lead :: tail) ++ rest.drop len.toNat = rest := by
            rw [← hx, List.take_append_drop]
          have hlen : (lead :: tail).length = len.toNat := by
            rw [← hx, List.length_take, Nat.min_eq_left hrest]
          split at h
          next hz =>
            subst lead
            cases tail with
            | nil => simp at h
            | cons b tail =>
              simp only at h
              split at h
              · contradiction
              next hprotect =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hb : b ≠ 0 := by intro hzero; subst b; omega
                have hp : 128 ≤ b.toNat := by omega
                have hw : (33 - len.toNat) + 1 + tail.length = 32 := by
                  simp only [List.length_cons] at hlen
                  omega
                have e : Quic.DerIntPut.encodeKept b tail = [2, len, 0, b] ++ tail := by
                  simp only [Quic.DerIntPut.encodeKept, hp, if_true]
                  change [2, UInt8.ofNat (0 :: b :: tail).length] ++ (0 :: b :: tail) = _
                  rw [hlen, UInt8.ofNat_toNat]
                  rfl
                have elen : (Quic.DerIntPut.encodeKept b tail).length = len.toNat + 2 := by
                  rw [e]
                  simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
                  omega
                have es : Quic.DerIntPut.encodeKept b tail ++ rest.drop len.toNat =
                    2 :: len :: rest := by
                  rw [e, List.append_assoc]
                  exact congrArg (fun xs => 2 :: len :: xs) hsplit
                rw [← es, ← elen]
                exact keptAgreement b tail _ _ hb hw
          next hn =>
            split at h
            · contradiction
            next hw =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hw' : (32 - len.toNat) + 1 + tail.length = 32 := by
                simp only [List.length_cons] at hlen
                omega
              have e : Quic.DerIntPut.encodeKept lead tail = [2, len, lead] ++ tail := by
                simp only [Quic.DerIntPut.encodeKept, show ¬128 ≤ lead.toNat by omega, if_false]
                rw [hlen, UInt8.ofNat_toNat]
                rfl
              have elen : (Quic.DerIntPut.encodeKept lead tail).length = len.toNat + 2 := by
                rw [e]
                simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
                omega
              have es : Quic.DerIntPut.encodeKept lead tail ++ rest.drop len.toNat =
                  2 :: len :: rest := by
                rw [e, List.append_assoc]
                exact congrArg (fun xs => 2 :: len :: xs) hsplit
              rw [← es, ← elen]
              exact keptAgreement lead tail _ _ hn hw'

end Quic.DerIntGet
