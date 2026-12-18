import Reference.QuicRecordSent

namespace Quic.RecordSent

/-- The enclosing operation owns the state. The reserved ring allocation
    lies beyond the fixed header and connection tables. No field of the
    packet being recorded establishes an accessible extent. -/
structure Valid (x : Input) : Prop where
  extent : x.extent < 2^64
  header : 1480 ≤ x.conn
  aligned : x.conn % 8 = 0
  separate : x.conn + 2520 ≤ x.ring
  ringAligned : x.ring % 8 = 0
  capacity : x.capacity ≤ 131071
  oldest : x.head < x.capacity
  reserved : x.used < x.capacity
  fits : x.ring + x.capacity * 128 ≤ x.extent
  packet : x.pn < 2^62
  space : x.space < 3
  flags : x.flags = 0 ∨ x.flags = 2 ∨ x.flags = 4 ∨ x.flags = 6
  refs : x.count ≤ 6
  bytes : x.size < 2^16
  room : x.inFlight → x.flight + x.size < 2^64
  roomEliciting : x.eliciting → x.outstanding + 1 < 2^64

end Quic.RecordSent
