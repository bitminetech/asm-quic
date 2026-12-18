import Expected.QuicSegmentAddLayout

namespace Quic.SegmentAdd.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)

structure Agrees (b : Buffers) (mem : Bytes) (x : Input) : Prop where
  valid : Nonempty (Valid x)
  extent : b.extent = x.size
  size : b.dataSize = x.extent
  state : ∀ i < b.extent, view mem b.state i = x.arena i
  source : ∀ i < b.dataSize, view mem b.data i = x.data i
  stream : readLE (view mem b.args) 0 8 = x.request.stream
  start : readLE (view mem b.args) 8 8 = x.request.start
  stop : readLE (view mem b.args) 16 8 = x.request.stop
  skip : readLE (view mem b.args) 24 8 = x.request.skip

end Quic.SegmentAdd.Registered
