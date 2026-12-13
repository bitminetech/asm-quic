import Reference.QuicDerIntGet

namespace Quic.DerIntGet

/-- ETHLIB provides the exact encoding for an unsigned 256-bit magnitude.
Any bytes after that encoding belong to the caller. -/
def CanonicalPrefix (suffix magnitude : List UInt8) (used : Nat) : Prop :=
  magnitude.length = 32 ∧ used ≤ suffix.length ∧
    0 < EthLib.Base.ByteOrder.ofBE magnitude ∧
    EthLib.Base.ByteOrder.ofBE magnitude < 256 ^ 32 ∧
    suffix.take used = Quic.DerIntPut.reference magnitude

end Quic.DerIntGet
