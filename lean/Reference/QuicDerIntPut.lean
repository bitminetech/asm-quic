import EthLib.Base.ByteOrder
import EthLib.Serialization.Der

namespace Quic.DerIntPut

/-- The caller supplies exactly 32 big-endian octets. ETHLIB defines the DER
INTEGER for the resulting unsigned value, including the zero encoding. -/
def reference (src : List UInt8) : List UInt8 :=
  EthLib.Serialization.Der.ecdsaInteger (EthLib.Base.ByteOrder.ofBE src)

end Quic.DerIntPut
