import Reference.QuicTPInt

namespace Quic.TPInt

open EthLib.Networking.Quic

/-- The value-length returned by the nested quic_vlen fits in one Varint byte. -/
def widthWord (value : UInt64) (valid : value.toNat < 2 ^ 62) : UInt64 :=
  UInt64.ofNat (Quic.Vlen.width value valid)

theorem widthWord_valid (value : UInt64) (valid : value.toNat < 2 ^ 62) :
    (widthWord value valid).toNat < 2 ^ 62 := by
  have := width_le ⟨value.toNat, valid⟩
  change Quic.Vlen.width value valid ≤ 8 at this
  simp [widthWord]
  omega

/-- Wire composition and the exact space condition for publication. -/
def ReferenceExpected : Prop :=
  ∀ (id value available : UInt64) (validID : id.toNat < 2 ^ 62)
      (validValue : value.toNat < 2 ^ 62),
    let wireID := Quic.Vput.encode id validID
    let wireLength := Quic.Vput.encode (widthWord value validValue) (widthWord_valid value validValue)
    let wireValue := Quic.Vput.encode value validValue
    let wire := wireID ++ wireLength ++ wireValue
    (Quic.Vlen.width value validValue = wireValue.length) ∧
    wireLength = [UInt8.ofNat wireValue.length] ∧
    3 ≤ wire.length ∧ wire.length ≤ 17 ∧
    result ⟨id.toNat, validID⟩ ⟨value.toNat, validValue⟩ available =
      (if available.toNat < wire.length then .error 1 else .ok wire)

end Quic.TPInt
