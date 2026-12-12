import Requirements.QuicSigalgsOk

namespace Quic.SigalgsOk

def ReferenceExpected : Prop :=
  ∀ bytes, offersP256 bytes = wireOffers bytes

end Quic.SigalgsOk
