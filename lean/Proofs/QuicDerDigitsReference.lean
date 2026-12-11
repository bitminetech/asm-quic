import Expected.QuicDerDigitsReference

namespace Quic.DerDigits
open EthLib.Networking.Libp2p.Tls

private def appendDigit (n : Nat) (byte : UInt8) : Except TlsCertError Nat := do
  EthLib.Base.ensure (48 ≤ byte.toNat ∧ byte.toNat ≤ 57) .certificate
  return n * 10 + (byte.toNat - 48)

private theorem fold_parse (bytes : List UInt8) (n : Nat) :
    (bytes.foldlM appendDigit n).toOption = parse n bytes := by
  induction bytes generalizing n with
  | nil => rfl
  | cons byte rest ih =>
    by_cases h : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57
    · simpa [List.foldlM, appendDigit, EthLib.Base.ensure, h, parse, bind, Except.bind, Except.toOption]
        using ih (n * 10 + (byte.toNat - 48))
    · simp [List.foldlM, appendDigit, EthLib.Base.ensure, h, parse, bind, Except.bind, Except.toOption]

theorem reference_correct : ReferenceExpected := by
  intro bytes
  have h := fold_parse bytes 0
  change (decimal bytes).toOption = parse 0 bytes at h
  rw [← h]
  cases hd : decimal bytes <;> simp [reference, hd, encode, Except.toOption]

end Quic.DerDigits
