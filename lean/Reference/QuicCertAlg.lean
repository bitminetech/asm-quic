import EthLib.Networking.Libp2p.TlsAlgorithm

namespace Quic.CertAlg

open EthLib.Networking.Libp2p.Tls

/-- RFC 8410 §§3 and 6, id-Ed25519 (1.3.101.112) with absent parameters. -/
def ed25519Oid : ByteArray := ⟨#[0x2b, 0x65, 0x70]⟩

/-- Both supported OBJECT IDENTIFIER contents fit the DER short length form.
The outer AlgorithmIdentifier SEQUENCE header has already been consumed. -/
def oidContent (oid : ByteArray) : List UInt8 :=
  6 :: UInt8.ofNat oid.size :: oid.data.toList

/-- Read an AlgorithmIdentifier with the pinned ETHLIB parser. Apply the local
two-algorithm policy and require its canonical DER encoding with absent parameters. -/
def reference (bytes : List UInt8) : BitVec 64 × BitVec 64 :=
  (0, match readAlgorithm ⟨0x30, bytes.toByteArray, .empty⟩ with
    | .error _ => 0
    | .ok (oid, parameters) =>
      if parameters.isEmpty = true ∧ bytes = oidContent oid then
        if oid.data = ecdsaSha256Oid.data then 1
        else if oid.data = ed25519Oid.data then 2 else 0
      else 0)

end Quic.CertAlg
