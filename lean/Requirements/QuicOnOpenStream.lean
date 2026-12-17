import Reference.QuicOnOpenStream
import Requirements.QuicAssignIDs

namespace Quic.OnOpenStream

open Quic.HeapAlloc

def idValue (s : AssignIDs.Stream) := s.id.elim noBlock fun v => v.val

/-- Only the selected active connection needs a stream list and a peer
    limit. A stale handle need not designate a slot at all. -/
structure History (x : Input) : Prop where
  header : StreamFree.Header x.layout.base x.arena
  links : StreamFree.Links x.layout.base x.arena x.layout.base.root x.members
  role : readLE x.arena (x.layout.base.conn + 16) 8 = if x.history.server then 1 else 0
  limit : readLE x.arena (x.layout.base.conn + 2080) 8 = x.history.peerLimit.val
  opened : readLE x.arena (x.layout.base.conn + 2152) 8 = x.history.opened
  valid : AssignIDs.Valid x.history
  ids : ∀ s ∈ x.history.newestFirst, readLE x.arena (x.layout.base.slot s.slot + 32) 8 = idValue s
  localHistory : ∀ s ∈ x.history.newestFirst, ∀ n ∈ s.id,
    n.val % 4 = (if x.history.server then 1 else 0) → n.val / 4 < x.history.opened

structure Valid (x : Input) : Prop where
  eventSize : readLE x.event 0 8 = 32
  eventKind : readLE x.event 8 8 = 3
  size : readLE x.arena 0 8 = x.extent
  version : readLE x.arena 8 8 = 1
  table : readLE x.arena 912 8 = 1480
  count : readLE x.arena 920 8 = x.connections
  streams : readLE x.arena 928 8 = x.layout.base.table
  slots : readLE x.arena 936 8 = x.streams
  heap : readLE x.arena 944 8 = x.heap
  aligned : x.heap % 64 = 0
  usable : x.heap < x.extent
  connBound : x.connections < 65536
  streamBound : x.streams ≤ 1048576
  extent : x.layout.base.table + x.streams * StreamAt.stride ≤ x.heap
  history : x.Active → History x
  capacity : readLE x.actions 0 8 = x.capacity
  payload : readLE x.actions 8 8 = 24
  length : readLE x.actions 16 8 = x.count
  used : 24 + x.count ≤ x.capacity
  whole : x.count % 8 = 0

end Quic.OnOpenStream
