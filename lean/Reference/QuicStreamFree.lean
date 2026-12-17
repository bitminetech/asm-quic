import Reference.QuicStreamDrop
import Reference.QuicConnAt
import Reference.QuicStreamIndex

namespace Quic.StreamFree

open Quic.HeapAlloc

/-- asm-quic 88a19746540dea0e80c9d04d447ef6aca6b8423a, include/state.inc,
    docs/reference/streams.md and docs/reference/node.md. The physical order
    of slots need not agree with the order of the connection's list. -/
structure Layout where
  connections : Nat
  streams : Nat
  owner : Nat
  index : Nat
  prior : List Nat
  later : List Nat

namespace Layout

def table (l : Layout) := StreamAt.tableOffset l.connections
def conn (l : Layout) := ConnAt.slotOffset ConnAt.tableOffset l.owner
def slot (l : Layout) (i : Nat) := StreamAt.slotOffset l.table i
def stream (l : Layout) := l.slot l.index
def root (l : Layout) := l.conn + 2184
def next (l : Layout) (i : Nat) := l.slot i + 24
def members (l : Layout) := l.prior ++ l.index :: l.later
def survivors (l : Layout) := l.prior ++ l.later

end Layout

def front (xs : List Nat) : Nat := xs.headD noBlock

/-- Each incoming link points to a live slot owned by this connection.
    The last link contains NONE, distinct from the heap's null offset. -/
inductive Links (l : Layout) (m : Bytes) : Nat → List Nat → Prop where
  | nil {p} (endLink : readLE m p 8 = noBlock) : Links l m p []
  | cons {p i rest}
      (link : readLE m p 8 = i)
      (valid : i < l.streams)
      (live : readLE m (l.slot i + 4) 4 = 1)
      (owner : readLE m (l.slot i + 8) 8 = l.owner)
      (tail : Links l m (l.next i) rest) : Links l m p (i :: rest)

structure Bounds (l : Layout) (heapStart : Nat) : Prop where
  connBound : l.connections < 65536
  ownerBound : l.owner < l.connections
  streamBound : l.streams ≤ 1048576
  extent : l.table + l.streams * StreamAt.stride ≤ heapStart

structure Header (l : Layout) (m : Bytes) : Prop where
  connTable : readLE m ConnAt.metadataOffset 8 = ConnAt.tableOffset
  connCount : readLE m 920 8 = l.connections
  streamTable : readLE m StreamAt.metadataOffset 8 = l.table
  streamCount : readLE m 936 8 = l.streams
  live : readLE m (l.conn + 4) 4 = 1

structure Directory (l : Layout) (m : Bytes) (heapStart : Nat) : Prop where
  bounds : Bounds l heapStart
  header : Header l m
  unique : l.members.Nodup
  links : Links l m l.root l.members

structure Input {m : Bytes} {n : Nat} (l : Layout) (heap : Heap m n)
    (tx rx : List Nat) : Prop where
  directory : Directory l m heap.start
  send : StreamDrop.Chain heap l.stream tx
  receive : StreamDropRx.Chain heap l.stream rx
  separate : (tx ++ rx).Nodup

def incoming (l : Layout) (p : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun _ i => l.next i) p

def bypass (l : Layout) : Write := ⟨incoming l l.root l.prior, 8, front l.later⟩
def clear (l : Layout) : Write := ⟨l.stream + 4, 4, 0⟩
def finish (l : Layout) (m : Bytes) : Bytes := (clear l).apply ((bypass l).apply m)

/-- Both queues are retired unconditionally, in order, using the evolving
    heap partition. Only the incoming index and the used flag are then
    overwritten. In particular the generation is preserved. -/
def Result (l : Layout) (n : Nat) (m : Bytes) (tx rx : List Nat) (out : Bytes) : Prop :=
  ∃ ws mid rs last, StreamDrop.Releases n l.stream m tx ws mid ∧
    StreamDropRx.Releases n l.stream mid rx rs last ∧
    (∀ w ∈ ws ++ rs ++ [bypass l, clear l], w.offset + w.width ≤ n) ∧
    out = finish l last

structure Survives (l : Layout) (original out : Bytes) : Prop where
  header : Header l out
  unique : l.survivors.Nodup
  removed : l.index ∉ l.survivors
  links : Links l out l.root l.survivors
  generation : readLE out l.stream 4 = readLE original l.stream 4
  free : readLE out (l.stream + 4) 4 = 0

def status : BitVec 64 := 0

end Quic.StreamFree
