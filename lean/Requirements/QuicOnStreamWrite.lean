import Reference.QuicOnStreamWrite

namespace Quic.OnStreamWrite
open Quic.HeapAlloc

/-- The two stream-owned chains are the ones traversed by a local reset.
    Their ownership and the partition of the heap come from the pre-state. -/
structure Owner (x : Input) (heap : Heap x.arena x.extent) : Prop where
  slot : StreamDrop.StreamSlot heap x.slot
  send : StreamDrop.Chain heap x.slot x.tx
  receive : StreamDropRx.Chain heap x.slot x.rx
  exclusive : (x.tx ++ x.rx).Nodup
  tail : x.tail = x.tx.getLast?.getD 0
  base : x.base ≤ x.written
  written : x.written < StreamRead.streamLimit

structure Valid (x : Input) : Prop where
  size : readLE x.event 0 8 = x.eventSize
  kind : readLE x.event 8 8 = 4
  whole : x.eventSize % 8 = 0
  payload : 32 + x.count ≤ x.eventSize
  state : readLE x.arena 0 8 = x.extent
  version : readLE x.arena 8 8 = 1
  aligned : x.table.toNat % 8 = 0
  fixed : 1480 ≤ x.table.toNat
  table : x.table.toNat + x.streams.toNat * 352 ≤ x.extent
  owner : x.offset ≠ 0 → ∃ h : Heap x.arena x.extent, Owner x h

end Quic.OnStreamWrite
