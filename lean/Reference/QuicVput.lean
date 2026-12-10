import Reference.QuicVlen

namespace Quic.Vput

/-- The shortest RFC 9000 wire encoding from the pinned ETHLIB reference. -/
def encode (value : UInt64) (bound : value.toNat < 2 ^ 62) : List UInt8 :=
  EthLib.Networking.Quic.Varint.encodeList ⟨value.toNat, bound⟩

/-- An ABI capacity failure leaves the output untouched. -/
def result (value available : UInt64) (bound : value.toNat < 2 ^ 62) :
    Except UInt64 (List UInt8) :=
  if available.toNat < Quic.Vlen.width value bound then .error 1
  else .ok (encode value bound)

end Quic.Vput
