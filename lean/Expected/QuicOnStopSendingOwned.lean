import Expected.QuicOnStopSendingLayout
import Expected.QuicStreamDropOutcome

namespace Quic.OnStopSending.Registered
open Quic.HeapAlloc Quic.HeapFree

variable {b : Buffers} {m : Bytes}

def lookup (r : Resources b m) :=
  StreamFind.first (BitVec.ofNat 64 r.peer.id.val)
    (PeerStream.slots r.peer.layout (view m b.state) r.peer.members)

/-- Caller ownership applies to the initial directory only. A miss carries
    no queues. The proof establishes both empty heads after peer creation. -/
structure Owned (r : Resources b m) where
  heap : Heap (view m b.state) b.extent
  layout : StreamFree.Bounds r.peer.layout.base heap.start
  tx : List Nat
  rx : List Nat
  separate : (tx ++ rx).Nodup
  existing : ∀ slot, lookup r = some slot →
    let off := r.peer.layout.base.slot slot.index.toNat
    StreamDrop.StreamSlot heap off ∧ StreamDrop.Chain heap off tx ∧ StreamDropRx.Chain heap off rx
  absent : lookup r = none → tx = [] ∧ rx = []

def retired (r : Resources b m) (o : Owned r) :=
  if (resolved r).offset = 0 then []
  else if StreamResetLocal.already (resolved r).arena (resolved r).offset then []
  else StreamDrop.retired (update (resolved r) r.errorCode) (resolved r).offset o.tx o.rx

structure Outcome (r : Resources b m) (o : Owned r) (actual : Bytes) : Prop where
  reference : ∃ final, Result b.extent (resolved r) r.errorCode o.tx o.rx final ∧
    ∀ i < b.extent, actual i = final i
  ownership : ∃ h : Heap actual b.extent, h.start = o.heap.start ∧ h.top = o.heap.top ∧
    ∀ off, (∃ block, allocatedBlock h off = some block) ↔
      off ∉ retired r o ∧ ∃ block, allocatedBlock o.heap off = some block

end Quic.OnStopSending.Registered
