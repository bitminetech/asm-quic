import Reference.QuicSegmentAdd

namespace Quic.SegmentAdd
open Quic.HeapAlloc (Bytes Heap readLE blockBytes headerBytes)

def Ordered (m : Bytes) : Nat → List Nat → Prop
  | _, [] => True
  | lower, n :: rest =>
    lower ≤ left m n ∧ left m n < right m n ∧ right m n < StreamRead.streamLimit ∧
    Ordered m (right m n) rest

/-- Ownership concerns the complete allocated records. The allocation size includes the buddy header. -/
def Record {m : Bytes} {size : Nat} (h : Heap m size) (n : Nat) :=
  ∃ b ∈ h.blocks, b.free = false ∧ n = h.start + b.offset + headerBytes ∧
    headerBytes + 24 + lengthAt m n ≤ blockBytes b.order

def Covered (m : Bytes) (nodes : List Nat) (i : Nat) :=
  ∃ n ∈ nodes, left m n ≤ i ∧ i < right m n

def Missing (gs : List Gap) (i : Nat) := ∃ g ∈ gs, g.start ≤ i ∧ i < g.stop

structure Input where
  arena : Bytes
  data : Bytes
  size : Nat
  extent : Nat
  request : Request
  nodes : List Nat

def Input.output (x : Input) := reference x.request x.nodes x.arena x.data
def Input.doneAt (x : Input) := readLE x.arena (x.request.stream + 312) 8

structure Valid (x : Input) where
  heap : Heap x.arena x.size
  slot : StreamDropRx.StreamSlot heap x.request.stream
  chain : StreamDropRx.Chain heap x.request.stream x.nodes
  space : ∀ n ∈ x.nodes, Record heap n
  ordered : Ordered x.arena x.doneAt x.nodes
  delivered : x.doneAt ≤ x.request.start
  interval : x.request.start ≤ x.request.stop
  limit : x.request.stop < StreamRead.streamLimit
  data : x.request.skip + x.request.count ≤ x.extent

end Quic.SegmentAdd
