import Requirements.QuicCertAlg

namespace Quic.CertAlg

def ReferenceExpected : Prop := ∀ bytes, reference bytes = (0, requiredKind bytes)

end Quic.CertAlg
