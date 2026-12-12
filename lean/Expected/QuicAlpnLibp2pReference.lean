import Requirements.QuicAlpnLibp2p

namespace Quic.AlpnLibp2p

def ReferenceExpected : Prop :=
  ∀ bytes, offersLibp2p bytes = wireOffers bytes

end Quic.AlpnLibp2p
