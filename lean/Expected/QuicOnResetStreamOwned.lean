import Expected.QuicOnResetStreamLayout
import Expected.QuicStreamDropRxContract

namespace Quic.OnResetStream.Registered
open Quic.HeapAlloc Quic.HeapFree

variable {b : Buffers} {m : Bytes}

def lookup (r : Resources b m) :=
  StreamFind.first (BitVec.ofNat 64 r.peer.id.val)
    (PeerStream.slots r.peer.layout (view m b.state) r.peer.members)

def accounted (m : Bytes) (conn off : Nat) : Prop :=
  readLE m (off+312) 8 ≤ readLE m (off+320) 8 ∧
  readLE m (conn+2144) 8 + (readLE m (off+320) 8 - readLE m (off+312) 8) ≤
    readLE m (conn+2136) 8

/-- A pre-existing receive queue belongs to the selected stream. Accounted
    deliveries never exceed the stream high-water mark. A directory miss
    supplies no queue or ownership of any newly-created slot. -/
structure Owned (r : Resources b m) where
  heap : Heap (view m b.state) b.extent
  layout : StreamFree.Bounds r.peer.layout.base heap.start
  rx : List Nat
  total : readLE (view m b.state) (r.peer.layout.base.conn+2144) 8 ≤
    readLE (view m b.state) (r.peer.layout.base.conn+2136) 8
  existing : ∀ slot, lookup r = some slot →
    let off := r.peer.layout.base.slot slot.index.toNat
    StreamDropRx.StreamSlot heap off ∧ StreamDropRx.Chain heap off rx ∧
      accounted (view m b.state) r.peer.layout.base.conn off
  absent : lookup r = none → rx = []

def retired (r : Resources b m) (o : Owned r) :=
  if accepted (resolved r) r.peer.layout.base.conn r.size then o.rx else []

structure Outcome (r : Resources b m) (o : Owned r) (actual : Bytes) : Prop where
  reference : ∃ final, Result b.extent (resolved r) r.peer.layout.base.conn r.errorCode r.size o.rx final ∧
    ∀ i < b.extent, actual i = final i
  ownership : ∃ h : Heap actual b.extent, h.start = o.heap.start ∧ h.top = o.heap.top ∧
    ∀ off, (∃ block, allocatedBlock h off = some block) ↔
      off ∉ retired r o ∧ ∃ block, allocatedBlock o.heap off = some block

end Quic.OnResetStream.Registered
