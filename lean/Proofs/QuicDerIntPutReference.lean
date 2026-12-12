import Reference.QuicDerIntPut

namespace Quic.DerIntPut

open EthLib.Base.ByteOrder
open EthLib.Serialization.Der (ecdsaInteger)

def encodeKept (first : UInt8) (rest : List UInt8) : List UInt8 :=
  let contents := if 128 ≤ first.toNat then 0 :: first :: rest else first :: rest
  [2, UInt8.ofNat contents.length] ++ contents

private theorem ofBE_zero_prefix (k : Nat) (xs : List UInt8) :
    ofBE (List.replicate k 0 ++ xs) = ofBE xs := by
  rw [ofBE_eq_foldl, List.foldl_append, ← ofBE_eq_foldl]
  have h : ofBE (List.replicate k (0 : UInt8)) = 0 := by
    rw [ofBE_eq_foldl]
    induction k with
    | zero => rfl
    | succ k ih => simpa only [List.replicate_succ, List.foldl_cons, Nat.mul_zero,
        Nat.zero_add] using ih
  rw [h, ← ofBE_eq_foldl]

private theorem ofBE_cons' (b : UInt8) (xs : List UInt8) :
    ofBE (b :: xs) = 256 ^ xs.length * b.toNat + ofBE xs := by
  rw [ofBE_eq_foldl, List.foldl_cons, foldl_ofBE]
  simp

private theorem ofBE_snoc (xs : List UInt8) (b : UInt8) :
    ofBE (xs ++ [b]) = 256 * ofBE xs + b.toNat := by
  rw [ofBE_eq_foldl, List.foldl_append, ← ofBE_eq_foldl, List.foldl_cons, List.foldl_nil]

private theorem ofNat_ofBE_snoc (xs : List UInt8) (b : UInt8) :
    UInt8.ofNat (ofBE (xs ++ [b])) = b := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', ofBE_snoc]
  have := b.toNat_lt
  omega

private theorem div_ofBE_snoc (xs : List UInt8) (b : UInt8) :
    ofBE (xs ++ [b]) / 256 = ofBE xs := by
  rw [ofBE_snoc]
  have := b.toNat_lt
  omega

private theorem toBE_go_roundtrip (xs written : List UInt8) :
    toBE.go xs.length (ofBE xs) written = xs ++ written := by
  have aux (ys : List UInt8) (written : List UInt8) :
      toBE.go ys.reverse.length (ofBE ys.reverse) written = ys.reverse ++ written := by
    induction ys generalizing written with
    | nil => rfl
    | cons b ys ih =>
      rw [List.reverse_cons, List.length_append, List.length_singleton, toBE.go,
        ofNat_ofBE_snoc, div_ofBE_snoc, ih]
      simp
  simpa using aux xs.reverse written

private theorem toBE_roundtrip (xs : List UInt8) :
    (toBE xs.length (ofBE xs)).toList = xs := by
  simpa [toBE] using toBE_go_roundtrip xs []

private theorem byteLength_roundtrip (b : UInt8) (bs : List UInt8) (hb : b ≠ 0) :
    byteLength (ofBE (b :: bs)) = (b :: bs).length := by
  let n := ofBE (b :: bs)
  have hb' : 1 ≤ b.toNat := by
    by_cases h : 1 ≤ b.toNat
    · exact h
    · exact (hb (UInt8.toNat.inj (by change b.toNat = 0; omega))).elim
  have hlo : 256 ^ bs.length ≤ n := by
    unfold n
    rw [ofBE_cons']
    have := Nat.mul_le_mul_left (256 ^ bs.length) hb'
    omega
  have hhi : n < 256 ^ (bs.length + 1) := ofBE_lt (b :: bs)
  have hn : n ≠ 0 := by
    have := Nat.pow_pos (n := bs.length) (by decide : 0 < (256 : Nat))
    omega
  have hp (k : Nat) : (256 : Nat) ^ k = 2 ^ (8*k) := by
    rw [Nat.pow_mul]
  rw [hp] at hlo hhi
  have hl := (Nat.le_log2 hn).2 hlo
  have hh := (Nat.log2_lt hn).2 hhi
  change byteLength n = _
  simp only [byteLength, hn, if_false, List.length_cons]
  omega

/-- A scan may skip exactly the supplied zero prefix. It retains the final byte
even when every source byte is zero. -/
theorem reference_eq_kept (k : Nat) (b : UInt8) (bs : List UInt8)
    (hsize : (List.replicate k 0 ++ b :: bs).length = 32)
    (hhead : b ≠ 0 ∨ bs = []) :
    reference (List.replicate k 0 ++ b :: bs) = encodeKept b bs := by
  have hbound : ofBE (List.replicate k 0 ++ b :: bs) < 256 ^ 32 := by
    rw [← hsize]
    exact ofBE_lt _
  unfold reference ecdsaInteger
  dsimp only
  rw [Nat.mod_eq_of_lt hbound, ofBE_zero_prefix]
  rcases hhead with hb | rfl
  · rw [byteLength_roundtrip b bs hb, toBE_roundtrip]
    rfl
  · by_cases hb : b = 0
    · subst b
      rfl
    · rw [byteLength_roundtrip b [] hb, toBE_roundtrip]
      rfl

end Quic.DerIntPut
