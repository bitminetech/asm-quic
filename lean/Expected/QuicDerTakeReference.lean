import Requirements.QuicDerTake

namespace Quic.DerTake

def ReferenceExpected : Prop := ∀ bytes tag, reference bytes tag = bounded bytes tag

end Quic.DerTake
