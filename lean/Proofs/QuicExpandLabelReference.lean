import Reference.QuicExpandLabel
import Proofs.AsmCrypto.HKDFSHA256.Reference

namespace Quic.ExpandLabel
open Crypto.Reference
variable {x : Input}

theorem encodedLength (x : Input) :
    (encode x).length = 10 + x.label.length + x.context.length := by
  simp [encode]
  omega

theorem keySize (h : Admitted x) : (key x).bytes.size = 32 := by
  simpa [key,ByteArray.size] using h.1

theorem infoSize (x : Input) : (info x).bytes.size = 10 + x.label.length + x.context.length := by
  simp [info,ByteArray.size,encodedLength]

theorem infoBound (h : Admitted x) : (info x).bytes.size ≤ 74 := by
  rw [infoSize]
  unfold Admitted at h
  omega

theorem layouts (h : Admitted x) : (key x).WellFormed ∧ (info x).WellFormed := by
  have k := keySize h
  have i := infoBound h
  unfold ByteList.WellFormed
  rw [k]
  simp [key,info] at i ⊢
  omega

theorem limits (h : Admitted x) :
    hkdfExpandScratchRequired (info x) ≤ 208 ∧ hkdfExpandOutputRequired x.length ≤ 88 ∧
      hkdfBlockCount x.length ≤ 2 := by
  have i := infoBound h
  unfold hkdfExpandScratchRequired hkdfExpandOutputRequired hkdfBlockCount
  have := h.2.2.2
  omega

theorem success (h : Admitted x) :
    hkdfExpand (key x) (info x) x.length 208 88 =
      .ok ⟨88,24,hkdfExpandBytes (key x).bytes (info x).bytes x.length⟩ := by
  have len : x.length ≤ hkdfMaxLength := Nat.le_trans h.2.2.2 (by decide)
  obtain ⟨work,out,_⟩ := limits h
  simp only [hkdfExpand,if_neg (Nat.not_lt.mpr len),
    if_neg (show ¬ (_ ∨ _) from not_or.mpr ⟨Nat.not_lt.mpr work,Nat.not_lt.mpr out⟩)]

theorem ethlib (h : Admitted x) :
    CryptoEth.Cryptography.Hash.Hkdf.expand x.secret.toByteArray (encode x).toByteArray x.length =
      .ok (⟨(reference x).toArray⟩ : ByteArray) := by
  have eq := hkdfExpand_ethlib (key x).bytes (info x).bytes x.length
    (Nat.le_of_eq (keySize h).symm) (Nat.le_trans h.2.2.2 (by decide))
  rw [show (⟨(reference x).toArray⟩ : ByteArray) = hkdfExpandBytes (key x).bytes (info x).bytes x.length by
    simp [reference]]
  exact eq

theorem resultLength (x : Input) : (reference x).length = x.length := by
  unfold reference
  rw [Array.length_toList]
  exact hkdfExpandBytes_size _ _ _

#print axioms success
#print axioms ethlib

end Quic.ExpandLabel
