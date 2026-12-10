import EthLib.Base.ByteOrder

namespace Quic.Put16

/-- The two least significant bytes, in network byte order. -/
def reference (value : UInt64) : Vector UInt8 2 :=
  EthLib.Base.ByteOrder.toBE 2 value.toNat

end Quic.Put16
