import EthLib.Networking.Quic.Varint

namespace Quic.Vlen

/-- The shortest RFC 9000 width in bytes, from the pinned ETHLIB reference. -/
def width (value : UInt64) (bound : value.toNat < 2 ^ 62) : Nat :=
  1 + EthLib.Networking.Quic.Varint.tailLength
    (EthLib.Networking.Quic.Varint.minWidth ⟨value.toNat, bound⟩)

end Quic.Vlen
