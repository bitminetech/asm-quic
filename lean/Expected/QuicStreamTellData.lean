import Expected.QuicStreamTellContract

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes)

def localBytes (b : Buffers) (mem : Bytes) : Bytes :=
  fun i => mem (b.arena.toNat + i)

def read64At (m : Bytes) (i : Nat) := BitVec.ofNat 64 (readLE m i 8)

def byteRun (m : Bytes) (base : Nat) (xs : List UInt8) : Prop :=
  ∀ i (hi : i < xs.length), m (base + i) = xs[i]

def streamHandle (b : Buffers) (m : Bytes) :=
  StreamHandle.result (BitVec.ofNat 64 b.layout.table) (BitVec.ofNat 64 b.layout.stream)
    (BitVec.ofNat 32 (readLE m b.layout.stream 4))

def connHandle (b : Buffers) (m : Bytes) :=
  ConnHandle.result (BitVec.ofNat 64 ConnAt.tableOffset) (BitVec.ofNat 64 b.layout.conn)
    (BitVec.ofNat 32 (readLE m b.layout.conn 4))

def readRequest (b : Buffers) (mem : Bytes) : Request :=
  let m := localBytes b mem
  let slot := b.layout.stream
  ⟨b.capacity,readLE mem (b.request.toNat + 16) 8,streamHandle b m,connHandle b m,
    read64At m (slot+32),read64At m (slot+40),read64At m (slot+56),read64At m (slot+112),
    ⟨read64At m 128,read64At m 120⟩,readLE m 136 8⟩

def readCredit (b : Buffers) (m : Bytes) : StreamCredit.State :=
  let s := b.layout.stream
  let c := b.layout.conn
  ⟨⟨read64At m (s+312),read64At m (s+336),read64At m (s+48)⟩,read64At m (s+328),
    ⟨read64At m (c+2144),read64At m (c+2128),read64At m (c+72)⟩⟩

def readState (b : Buffers) (mem : Bytes) (queue : List Segment) : State :=
  let m := localBytes b mem
  ⟨readLE mem (b.actions.toNat+16) 8, readCredit b m,read64At m (b.layout.stream+344),
   readLE m (b.layout.conn+2176) 8,readLE m (b.layout.conn+2168) 8,queue,[],[],false⟩

structure SegmentAt (m : Bytes) (x : Segment) : Prop where
  offset : readLE m (x.block + 8) 8 = x.offset
  size : readLE m (x.block + 16) 8 = x.data.length
  payload : byteRun m (x.block + 24) x.data

def Ordered : Nat → List Segment → Prop
  | _, [] => True
  | start, x :: xs => start ≤ x.offset ∧ Ordered (x.offset + x.data.length) xs

structure Valid (q : Request) (s : State) : Prop where
  count : 24 + s.count ≤ q.extent
  aligned : s.count % 8 = 0
  peerLimit : s.peerMax ≤ 2^60
  peerDone : s.peerDone ≤ 2^60
  streams : q.maxStreams ≤ 2^60
  acked : s.ackTold ≤ q.acked
  credit : StreamCredit.valid q.windows s.credit
  ordered : Ordered s.credit.stream.consumed.toNat s.queue
  extent : ∀ x ∈ s.queue, 0 < x.data.length ∧
    x.offset + x.data.length ≤ s.credit.stream.advertised.toNat
  accounted : s.credit.connection.consumed.toNat + (s.queue.flatMap Segment.data).length ≤
    s.credit.connection.advertised.toNat

/-- The arena carries the directory, disjoint ownership chains and allocator
    partition used at the eventual StreamFree call. No output or padding
    contents are assumed. -/
structure Inputs (b : Buffers) (mem : Bytes) (queue : List Segment) (tx : List Nat) where
  heap : Heap (localBytes b mem) b.extent
  owner : StreamFree.Input b.layout heap tx (queue.map Segment.block)
  conn : readLE mem b.request.toNat 8 = b.layout.conn
  slot : readLE mem (b.request.toNat + 8) 8 = b.layout.stream
  capacity : readLE mem b.actions.toNat 8 = b.capacity
  offset : readLE mem (b.actions.toNat + 8) 8 = 24
  valid : Valid (readRequest b mem) (readState b mem queue)
  contents : ∀ x ∈ queue, SegmentAt (localBytes b mem) x
  owns : ∀ x ∈ queue, ∃ block,
    HeapFree.allocatedBlock heap x.block = some block ∧
    headerBytes + 24 + x.data.length ≤ blockBytes block.order

structure Topology where
  start : Nat
  top : Nat
  blocks : Block → Prop
  freeList : Nat → List Nat

def Inputs.topology {b mem queue tx} (a : Inputs b mem queue tx) : Topology :=
  ⟨a.heap.start,a.heap.top,(· ∈ a.heap.blocks),a.heap.freeList⟩

end Quic.StreamTell.Registered
