import EthLib.Networking.Quic.Tls.Extensions

namespace Quic.AlpnLibp2p

open EthLib.Networking.Quic.Tls

/-- The opaque protocol identifier from the pinned libp2p QUIC specification. -/
def protocol : List UInt8 := [0x6c, 0x69, 0x62, 0x70, 0x32, 0x70]

/-- Test membership after decoding the entire extension data. -/
def offersLibp2p (bytes : List UInt8) : Bool :=
  match decodePayload .alpn ⟨16, bytes.toByteArray⟩ with
  | .ok (.alpn protocols) => protocols.any (fun name => name.data.toList == protocol)
  | _ => false

/-- Status is zero, including for malformed extension data. -/
def reference (bytes : List UInt8) : BitVec 64 × BitVec 64 :=
  (0, if offersLibp2p bytes then 1 else 0)

end Quic.AlpnLibp2p
