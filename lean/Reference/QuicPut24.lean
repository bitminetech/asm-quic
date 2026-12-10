import EthLib.Base.ByteOrder

namespace Quic.Put24

/-- The three low bytes of `value` in network order, from pinned EthLib. -/
def encode (value : UInt64) : List UInt8 :=
  (EthLib.Base.ByteOrder.toBE 3 value.toNat).toList

/-- A byte-level expansion of the pinned reference. -/
theorem encode_bytes (value : UInt64) :
    encode value =
      [UInt8.ofNat (value.toNat / 256 / 256),
       UInt8.ofNat (value.toNat / 256), UInt8.ofNat value.toNat] := by
  rfl

end Quic.Put24
