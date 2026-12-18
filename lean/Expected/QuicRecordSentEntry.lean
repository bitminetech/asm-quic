import Requirements.QuicRecordSent
import Expected.QuicRecordSentLayout

namespace Quic.RecordSent.Registered
open Quic.Baseline Quic.HeapAlloc

structure Agrees (b : Buffers) (mem : Bytes) (x : Input) : Prop where
  valid : Valid x
  extent : b.extent = x.extent
  state : ∀ i < b.extent, view mem b.state i = x.arena i
  request : ∀ i < 144, view mem b.request i = x.request i

end Quic.RecordSent.Registered
