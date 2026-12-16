import Expected.QuicRefLostRouting

namespace Quic.RefLost.Registered

theorem route_by_tag (tag : UInt8) :
    route tag = (match tag.toNat with
      | 1 => .crypto
      | 2 => .lookup 0
      | 3 => .advertise 128
      | 4 => .lookup 4096
      | 5 => .advertise 256
      | 6 => .advertise 64
      | 7 => .lookup 512
      | 8 => .lookup 1024
      | 9 => .retire
      | _ => .ignore) := by
  cases tag with
  | ofBitVec a => cases a; decide +revert +kernel

end Quic.RefLost.Registered
