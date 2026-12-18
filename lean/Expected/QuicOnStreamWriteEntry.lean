import Requirements.QuicOnStreamWrite
import Expected.QuicOnStreamWriteLayout

namespace Quic.OnStreamWrite.Registered
open Quic.Baseline Quic.HeapAlloc

structure Agrees (b : Buffers) (mem : Bytes) (x : Input) : Prop where
  valid : Valid x
  extent : b.extent = x.extent
  size : b.eventSize = x.eventSize
  state : ∀ i < b.extent, view mem b.state i = x.arena i
  event : ∀ i < b.eventSize, view mem b.event i = x.event i

def lookupValues (x : Input) : Slot.Registered.Inputs :=
  ⟨x.table, x.streams, 352, x.handle, x.header⟩

end Quic.OnStreamWrite.Registered
