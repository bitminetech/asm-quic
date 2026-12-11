import EthLib.Networking.Libp2p.Tls

namespace Quic.DerDigits

/-- The parsed decimal is encoded as a machine word. The all-ones word is
the existing malformed-field outcome. Both outcomes complete the call. -/
def reference (bytes : List UInt8) : BitVec 64 × BitVec 64 :=
  (0, match EthLib.Networking.Libp2p.Tls.decimal bytes with
  | .ok n => BitVec.ofNat 64 n
  | .error _ => -1)

end Quic.DerDigits
