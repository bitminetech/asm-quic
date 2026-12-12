import Reference.QuicExtUnderstood

namespace Quic.ExtUnderstood

/-- DER content encodings of the six OIDs permitted by the local policy. -/
def allowedOids : List (List UInt8) :=
  [[0x55, 0x1d, 14], [0x55, 0x1d, 15], [0x55, 0x1d, 17],
   [0x55, 0x1d, 19], [0x55, 0x1d, 35], [0x55, 0x1d, 37]]

end Quic.ExtUnderstood
