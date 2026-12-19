import Expected.QuicFrameStreamLayout

namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc Quic.HeapFree

def Agree (n : Nat) (x y : Bytes) := ∀ i < n, x i = y i

variable {b : Buffers} {m : Bytes}

/-- Only the declared arena is borrowed. Its invariants must hold for
any choice of bytes beyond the end of that arena. -/
structure Storage (n : Nat) (l : PeerStream.Layout) (members nodes : List Nat)
    (h : Header) (arena : Bytes) where
  input : PeerStream.Input l n arena members h.id
  heap : Heap arena n
  layout : StreamFree.Bounds l.base heap.start
  existing : ∀ slot, StreamFind.first (BitVec.ofNat 64 h.id.val)
      (PeerStream.slots l arena members) = some slot →
    let off := l.base.slot slot.index.toNat
    StreamDropRx.StreamSlot heap off ∧ StreamDropRx.Chain heap off nodes ∧
      (∀ i ∈ nodes, SegmentAdd.Record heap i) ∧
      SegmentAdd.Ordered arena (readLE arena (off+312) 8) nodes
  absent : StreamFind.first (BitVec.ofNat 64 h.id.val)
    (PeerStream.slots l arena members) = none → nodes = []

structure Owned (r : Resources b m) where
  layout : PeerStream.Layout
  members : List Nat
  rx : List Nat
  conn : r.q.conn = layout.base.conn
  valid : ∀ h, decoded r = some h → ∀ arena, Agree b.extent (view m b.state) arena →
    Storage b.extent layout members rx h arena

variable {r : Resources b m}

def expected (o : Owned r) := reference b.extent o.layout (view m b.state)
  (view m b.packet) o.members o.rx r.q

def Outcome (o : Owned r) (actual : Bytes) :=
  Agree b.extent actual (expected o).arena

/-- Facts to establish at the call site. No grant depends on prior
contents of the stack or outcome. -/
structure Staged (o : Owned r) (h : Header) (mem : Bytes) : Prop where
  parsed : decoded r = some h
  arena : Agree b.extent (view m b.state) (view mem b.state)
  source : Agree (h.skip+h.count) (fun i => view m b.packet (h.base+i))
    (view mem (b.receiver h).data)
  owner : readLE mem b.inner.request.toNat 8 = r.q.conn
  query : readLE mem (b.inner.request.toNat+8) 8 = h.id.val
  offset : readLE mem (b.inner.request.toNat+16) 8 = h.offset
  count : readLE mem (b.inner.request.toNat+24) 8 = h.count
  skip : readLE mem (b.inner.request.toNat+32) 8 = h.skip
  final : readLE mem (b.inner.request.toNat+40) 8 = h.size.fin

namespace Staged

variable {h : Header} {o : Owned r} {mem : Bytes} (s : Staged o h mem)

def storage := o.valid h s.parsed _ s.arena

def resources : OnStreamFrame.Registered.Resources (b.receiver h) mem :=
  ⟨⟨o.layout,h.id,o.members,s.owner.trans o.conn,s.query,s.storage.input⟩,
    h.size,s.offset,s.count,s.skip,s.final,
    by change (if h.fin then 1 else 0) ≤ 1; split <;> decide,
    by change h.cursor % 8 ≤ 7; omega,Nat.le_refl _⟩

def owned : OnStreamFrame.Registered.Owned s.resources :=
  ⟨s.storage.heap,s.storage.layout,o.rx,s.storage.existing,s.storage.absent⟩

end Staged
end Quic.FrameStream.Registered
