import Expected.QuicLowSReference

namespace Quic.LowS

open EthLib.Base.ByteOrder
open EthLib.Cryptography.Secp256k1 (Fn)
open EthLib.Cryptography.Secp256k1.Ecdsa (isLowS)

theorem reference_correct : ReferenceExpected := by
  intro s
  unfold normalize required
  split <;> rename_i valid
  · have notInvalid : ¬ (s = 0 ∨ Fn.modulus ≤ s) := by omega
    simp only [notInvalid, ↓reduceIte, isLowS, decide_eq_true_eq, Option.map_some]
    split <;> rename_i low
    · rfl
    · rw [Fin.neg_def]
      congr 1
      change (Fn.modulus - s) % Fn.modulus = Fn.modulus - s
      exact Nat.mod_eq_of_lt (by omega)
  · have invalid : s = 0 ∨ Fn.modulus ≤ s := by omega
    simp [invalid]

theorem reference_bytes (input : Vector UInt8 32) :
    reference input =
      match required (ofBE input.toList) with
      | none => (2, input)
      | some v => (0, toBE 32 v) := by
  unfold reference
  rw [← reference_correct (ofBE input.toList)]
  cases normalize (ofBE input.toList) <;> rfl

theorem required_nonzero_low {s v : Nat} (h : required s = some v) :
    0 < v ∧ v ≤ Fn.modulus / 2 := by
  unfold required at h
  split at h
  · contradiction
  · rename_i valid
    simp only [Option.some.injEq] at h
    split at h <;> omega

theorem required_rejects {s : Nat} :
    required s = none ↔ s = 0 ∨ Fn.modulus ≤ s := by
  unfold required
  split <;> simp_all

end Quic.LowS

namespace Quic.LowS

open EthLib.Base.ByteOrder

private theorem readSnoc (bytes : List UInt8) (b : UInt8) :
    ofBE (bytes ++ [b]) = 256 * ofBE bytes + b.toNat := by
  simp only [ofBE_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem goEncode (bytes tail : List UInt8) :
    toBE.go bytes.length (ofBE bytes) tail = bytes ++ tail := by
  rw [← List.reverse_reverse bytes]
  generalize bytes.reverse = reversed
  induction reversed generalizing tail with
  | nil => rfl
  | cons b reversed ih =>
    rw [List.reverse_cons, List.length_append, List.length_singleton, readSnoc, toBE.go]
    have digit := b.toNat_lt
    have q : (256 * ofBE reversed.reverse + b.toNat) / 256 = ofBE reversed.reverse := by omega
    have r : UInt8.ofNat (256 * ofBE reversed.reverse + b.toNat) = b := by
      rw [← UInt8.toNat_inj]
      change (256 * ofBE reversed.reverse + b.toNat) % 256 = b.toNat
      omega
    rw [q, r, ih, List.append_assoc]
    rfl

theorem encode_decode {n : Nat} (v : Vector UInt8 n) : toBE n (ofBE v.toList) = v := by
  apply Vector.toList_inj.mp
  have list : (toBE n (ofBE v.toList)).toList = toBE.go n (ofBE v.toList) [] := by
    simp [toBE, Vector.toList]
  rw [list]
  have result := goEncode v.toList []
  simpa using result

end Quic.LowS
