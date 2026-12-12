import EthLib.Networking.Quic.Tls.Extensions

namespace Quic.SigalgsOk

open EthLib.Networking.Quic.Tls

/-- Match the complete RFC 9846 signature_algorithms payload, including the
    extension-data length bound and exact consumption of the vector. -/
def offersP256 (bytes : List UInt8) : Bool :=
  match decodePayload .signatureAlgorithms ⟨13, bytes.toByteArray⟩ with
  | .ok (.signatureAlgorithms schemes) => schemes.contains 0x0403
  | _ => false

/-- A parsed offer, a valid list with no match, and malformed input all complete
    normally. The output is one only for the parsed offer. -/
def reference (bytes : List UInt8) : BitVec 64 × BitVec 64 :=
  (0, if offersP256 bytes then 1 else 0)

end Quic.SigalgsOk
