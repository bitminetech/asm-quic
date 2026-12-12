import EthLib.Base.ByteOrder
import EthLib.Serialization.Der

namespace Quic.DerSigPut

/-- Encode the two 32-octet big-endian unsigned scalars in the input.
The encoding applies to every pair, including zero in either position. -/
def reference (src : List UInt8) : List UInt8 :=
  let r := EthLib.Base.ByteOrder.ofBE (src.take 32)
  let s := EthLib.Base.ByteOrder.ofBE (src.drop 32)
  (EthLib.Serialization.Der.encodeEcdsaSignature r s).data.toList

end Quic.DerSigPut
