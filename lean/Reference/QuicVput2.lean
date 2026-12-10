import EthLib.Networking.Quic.Varint

namespace Quic.Vput2

/-- RFC 9000's two-byte representation, including for values below 64. -/
def encode (value : UInt64) (bound : value.toNat < 16384) : List UInt8 :=
  EthLib.Networking.Quic.Varint.encodeWithList 1
    ⟨value.toNat, by omega⟩ (by simpa [EthLib.Networking.Quic.Varint.capacity,
      EthLib.Networking.Quic.Varint.tailLength] using bound)

theorem encode_bytes (value : UInt64) (bound : value.toNat < 16384) :
    encode value bound = [UInt8.ofNat (64 + value.toNat / 256), UInt8.ofNat value.toNat] := by
  rfl

end Quic.Vput2
