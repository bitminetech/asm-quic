import Requirements.QuicDerDigits

namespace Quic.DerDigits

def ReferenceExpected : Prop :=
  ∀ bytes, reference bytes = (0, encode (parse 0 bytes))

end Quic.DerDigits
