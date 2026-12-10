import EthLib.Networking.Quic.Varint

namespace Quic.Vget

/-- Decode one integer and preserve the unread suffix, including longer wire encodings. -/
def reference (wire : List UInt8) : Except UInt64 (Nat × Nat × List UInt8) :=
  match EthLib.Networking.Quic.Varint.decodeList wire with
  | .error _ => .error 2
  | .ok (value, rest) => .ok (wire.length - rest.length, value.val, rest)

end Quic.Vget
