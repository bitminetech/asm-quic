import Requirements.QuicCertSpki

namespace Quic.CertSpki

def ReferenceExpected : Prop := ∀ bytes, reference bytes = (0, requiredKind bytes)

end Quic.CertSpki
