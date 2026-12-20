import Proofs.QuicOnClientHelloOfferList

namespace Quic.OnClientHello.Registered

/-- Word operands checked against the end of an extension or its list. -/
inductive InnerField where
  | version
  | groups
  | group
  | shares
  | shareGroup
  | shareLength
  deriving DecidableEq

def InnerField.reader : InnerField → Field
  | .version => .version
  | .groups => .groups
  | .group => .group
  | .shares => .shares
  | .shareGroup => .shareGroup
  | .shareLength => .shareLength

def OfferList.element : OfferList → InnerField
  | .versions => .version
  | .groups => .group

end Quic.OnClientHello.Registered
