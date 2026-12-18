import Expected.QuicOnStreamFrameLayout
import Expected.QuicStreamDropRxContract

namespace Quic.OnStreamFrame.Registered
open Quic.HeapAlloc Quic.HeapFree

variable {b : Buffers} {m : Bytes}

def lookup (r : Resources b m) :=
  StreamFind.first (BitVec.ofNat 64 r.peer.id.val)
    (PeerStream.slots r.peer.layout (view m b.state) r.peer.members)

/-- Only an existing stream has a queue at entry. A fresh slot receives
an empty queue from peer selection. -/
structure Owned (r : Resources b m) where
  heap : Heap (view m b.state) b.extent
  layout : StreamFree.Bounds r.peer.layout.base heap.start
  rx : List Nat
  existing : ∀ slot, lookup r = some slot →
    let off := r.peer.layout.base.slot slot.index.toNat
    StreamDropRx.StreamSlot heap off ∧ StreamDropRx.Chain heap off rx ∧
      (∀ n ∈ rx, SegmentAdd.Record heap n) ∧
      SegmentAdd.Ordered (view m b.state) (readLE (view m b.state) (off+312) 8) rx
  absent : lookup r = none → rx = []

variable {r : Resources b m}

def expected (o : Owned r) :=
  reference b.extent b.dataSize r.peer.layout (view m b.state) r.peer.members r.peer.id r.size o.rx (view m b.data)

def segmentInput (o : Owned r) : SegmentAdd.Input :=
  let m' := credited (resolved r) r.peer.layout.base.conn r.size
  ⟨bounded b.extent m',bounded b.dataSize (view m b.data),b.extent,b.dataSize,clipped m' (resolved r).offset r.size,o.rx⟩

def Outcome (o : Owned r) (actual : Bytes) : Prop :=
  ∀ i < b.extent, actual i = (expected o).arena i

end Quic.OnStreamFrame.Registered
