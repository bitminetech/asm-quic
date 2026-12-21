import Expected.QuicConnTellContract
import Expected.QuicStreamTellData

namespace Quic.ConnTell.Registered

open Quic.HeapAlloc (Bytes Heap readLE headerBytes blockBytes)
open Quic.StreamTell.Registered (read64At SegmentAt Ordered)
open Quic.StreamTell (Segment)

def localBytes (b : Buffers) (mem : Bytes) : Bytes :=
  fun i => mem (b.arena.toNat + i)

def slice (m : Bytes) (start size : Nat) := (List.range size).map fun i => m (start + i)

def readRequest (b : Buffers) (mem : Bytes) : Request :=
  let m := localBytes b mem
  let c := b.layout.conn
  let handle := ConnHandle.result (BitVec.ofNat 64 ConnAt.tableOffset) (BitVec.ofNat 64 c)
    (BitVec.ofNat 32 (readLE m c 4))
  ⟨b.capacity, readLE mem b.reserve.toNat 8,read64At m (c+8),read64At m (c+16),handle,
    read64At m (c+24),read64At m (c+32),slice m (c+40) 32,
    slice m (c+2392) (readLE m (c+2384) 8),read64At m (c+88),read64At m (c+80),
    ⟨read64At m 128,read64At m 120⟩,readLE m 136 8⟩

def readCursor (b : Buffers) (mem : Bytes) : Cursor :=
  let m := localBytes b mem
  let c := b.layout.conn
  ⟨readLE mem (b.actions.toNat+16) 8,
    ⟨read64At m (c+2144),read64At m (c+2128),read64At m (c+72)⟩,
    readLE m (c+2176) 8,readLE m (c+2168) 8⟩

def readStream (l : Layout) (m : Bytes) (i : Nat) (queue : List Segment) : Stream :=
  let s := l.slot i
  let handle := StreamHandle.result (BitVec.ofNat 64 l.table) (BitVec.ofNat 64 s)
    (BitVec.ofNat 32 (readLE m s 4))
  ⟨i,handle,read64At m (s+32),read64At m (s+40),read64At m (s+56),read64At m (s+112),
    ⟨read64At m (s+312),read64At m (s+336),read64At m (s+48)⟩,
    read64At m (s+328),read64At m (s+344),queue⟩

def payload (x : Stream) := x.queue.flatMap Segment.data
def peer (x : Stream) := if x.credit.flags &&& 1 = 0 then 1 else 0
def blocks (tx : Nat → List Nat) (x : Stream) := tx x.index ++ x.queue.map Segment.block

structure Sound (x : Stream) : Prop where
  acked : x.told ≤ x.acked
  credit : StreamCredit.validCredit x.credit
  ordered : Ordered x.credit.consumed.toNat x.queue
  extent : ∀ y ∈ x.queue, 0 < y.data.length ∧ y.offset + y.data.length ≤ x.credit.advertised.toNat

structure Valid (q : Request) (c : Cursor) (xs : List Stream) : Prop where
  count : 24 + c.count ≤ q.extent
  aligned : c.count % 8 = 0
  peerLimit : c.peerMax ≤ 2^60
  peerDone : c.peerDone + (xs.map peer).sum ≤ 2^60
  streams : q.maxStreams ≤ 2^60
  windows : q.windows.stream.toNat < 2^60 ∧ q.windows.connection.toNat < 2^60
  credit : StreamCredit.validCredit c.credit
  accounted : c.credit.consumed.toNat + (xs.flatMap payload).length ≤ c.credit.advertised.toNat
  valid : ∀ x ∈ xs, Sound x

structure Owned (l : Layout) {m : Bytes} {n : Nat} (h : Heap m n)
    (tx : Nat → List Nat) (x : Stream) : Prop where
  fields : readStream l m x.index x.queue = x
  send : StreamDrop.Chain h (l.slot x.index) (tx x.index)
  receive : StreamDropRx.Chain h (l.slot x.index) (x.queue.map Segment.block)
  contents : ∀ y ∈ x.queue, SegmentAt m y
  owns : ∀ y ∈ x.queue, ∃ block, HeapFree.allocatedBlock h y.block = some block ∧
    headerBytes + 24 + y.data.length ≤ blockBytes block.order

def Layout.base (l : Layout) := l.focus [] 0 []

/-- The prefix lists retained slots only. A released slot is removed from
    the directory before the next call. Its saved successor remains valid. -/
structure Pending (l : Layout) {m : Bytes} {n : Nat} (h : Heap m n)
    (tx : Nat → List Nat) (prior : List Nat) (xs : List Stream) : Prop where
  bounds : StreamFree.Bounds l.base h.start
  header : StreamFree.Header l.base m
  unique : (prior ++ xs.map Stream.index).Nodup
  links : StreamFree.Links l.base m l.base.root (prior ++ xs.map Stream.index)
  separate : (xs.flatMap (blocks tx)).Nodup
  owned : ∀ x ∈ xs, Owned l h tx x

structure Inputs (b : Buffers) (mem : Bytes) (xs : List Stream) (tx : Nat → List Nat) where
  heap : Heap (localBytes b mem) b.extent
  pending : Pending b.layout heap tx [] xs
  conn : readLE mem b.request.toNat 8 = b.layout.conn
  capacity : readLE mem b.actions.toNat 8 = b.capacity
  offset : readLE mem (b.actions.toNat + 8) 8 = 24
  key : (readRequest b mem).key.length ≤ 128
  valid : Valid (readRequest b mem) (readCursor b mem) xs

end Quic.ConnTell.Registered
