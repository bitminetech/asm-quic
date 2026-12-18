import EthLib.Networking.Libp2p.TlsSpki
import Reference.QuicCertAlg

namespace Quic.CertSpki
open EthLib.Networking.Libp2p.Tls
open EthLib.Serialization

/-- Consume the entire canonical AlgorithmIdentifier. Point validation and
signature verification belong to the cryptographic verifier. -/
def algorithm (encoded : List UInt8) : BitVec 64 :=
  match der (Der.exact 0x30 encoded.toByteArray) >>= readAlgorithm with
  | .error _ => 0
  | .ok (oid, parameter) =>
    if oid.data = ecPublicKeyOid.data then
      match Der.exact 6 parameter >>= Der.oid with
      | .ok curve => if curve.data = p256Oid.data then 1 else 0
      | .error _ => 0
    else if oid.data = CertAlg.ed25519Oid.data ∧ parameter.isEmpty then 2 else 0

/-- RFC 5480 §§2.1 and 2.2 and RFC 8410 §§3 and 6. The caller has consumed
the outer SEQUENCE. Check both DER lengths, the unused-bit count, and
the uncompressed-point marker. The remaining key octets are arbitrary. -/
def reference (bytes : List UInt8) : BitVec 64 × BitVec 64 :=
  (0, if bytes.length = 89 then
        if bytes.take 21 = [0x30,19] ++ CertAlg.oidContent ecPublicKeyOid ++ CertAlg.oidContent p256Oid ∧
            (bytes.drop 21).take 4 = [3,66,0,4] ∧ algorithm (bytes.take 21) = 1 then 1 else 0
      else if bytes.length = 42 then
        if bytes.take 7 = [0x30,5] ++ CertAlg.oidContent CertAlg.ed25519Oid ∧
            (bytes.drop 7).take 3 = [3,33,0] ∧ algorithm (bytes.take 7) = 2 then 2 else 0
      else 0)

end Quic.CertSpki
