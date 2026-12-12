import Requirements.QuicPbKey

namespace Quic.PbKey

def ReferenceExpected : Prop :=
  ∀ input : List UInt8, outcome input = headerResult input

end Quic.PbKey
