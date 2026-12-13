import Reference.QuicCertAlg

namespace Quic.CertAlg

/-- RFC 5758 §3.2, DER OBJECT IDENTIFIER for ecdsa-with-SHA256. -/
def p256Content : List UInt8 := [6, 8, 0x2a, 0x86, 0x48, 0xce, 0x3d, 4, 3, 2]

/-- RFC 8410 §§3 and 6, DER OBJECT IDENTIFIER for id-Ed25519. -/
def edContent : List UInt8 := [6, 3, 0x2b, 0x65, 0x70]

def requiredKind (bytes : List UInt8) : BitVec 64 :=
  if bytes = p256Content then 1 else if bytes = edContent then 2 else 0

end Quic.CertAlg
