import EthLib.Base.ByteOrder

namespace Quic.Put16

/-- The two least significant bytes, in network byte order. -/
def reference (value : UInt64) : Vector UInt8 2 :=
  EthLib.Base.ByteOrder.toBE 2 value.toNat

/-- The reference emits the second-lowest byte followed by the lowest byte. -/
theorem reference_bytes (value : UInt64) :
    (reference value).toList = [UInt8.ofNat (value.toNat / 256), UInt8.ofNat value.toNat] := by
  rfl

end Quic.Put16
