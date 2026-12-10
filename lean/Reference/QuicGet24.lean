import EthLib.Base.ByteOrder

namespace Quic.Get24

/-- The three network-order bytes read by `quic_get24`. -/
def reference (b0 b1 b2 : UInt8) : Nat :=
  EthLib.Base.ByteOrder.ofBE [b0, b1, b2]

/-- The imported reference agrees with the three-byte positional requirement. -/
theorem reference_eq (b0 b1 b2 : UInt8) :
    reference b0 b1 b2 = 65536 * b0.toNat + 256 * b1.toNat + b2.toNat := by
  simp [reference, EthLib.Base.ByteOrder.ofBE_eq_foldl]
  omega

/-- Every result fits in 24 bits. -/
theorem reference_lt (b0 b1 b2 : UInt8) : reference b0 b1 b2 < 2 ^ 24 := by
  have h := EthLib.Base.ByteOrder.ofBE_lt [b0, b1, b2]
  simpa [reference] using h

end Quic.Get24

-- Fixed examples from the positional base-256 definition, including both bounds.
example : Quic.Get24.reference 0 0 0 = 0 := by decide
example : Quic.Get24.reference 0x12 0x34 0x56 = 0x123456 := by decide
example : Quic.Get24.reference 0xff 0xff 0xff = 0xffffff := by decide
