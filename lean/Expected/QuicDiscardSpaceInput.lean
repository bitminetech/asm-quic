import Expected.QuicDiscardSpaceLayout
import Expected.QuicDropSpaceRecordsContract

namespace Quic.DiscardSpace.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.DropSpaceRecords (Request decode Ring ring Accounting readWord)

def Owns {m : Bytes} {n : Nat} (h : Heap m n) (payload size : Nat) :=
  ∃ b, HeapFree.allocatedBlock h payload = some b ∧
    HeapAlloc.headerBytes + size ≤ HeapAlloc.blockBytes b.order

/-- Internal callers provide a live slot and the node's encoded allocator.
    The allocation size comes from the caller, independently of the header. -/
structure Node (m : Bytes) (n c : Nat) where
  heap : Heap m n
  table : readWord m 912 = ConnAt.tableOffset
  count : readWord m 920 < 65536
  index : Nat
  occupied : index < readWord m 920
  offset : c = ConnAt.tableOffset + ConnAt.stride * index
  live : readLE m (c + 4) 4 = 1
  room : ConnAt.tableOffset + ConnAt.stride * readWord m 920 ≤ heap.start

/-- Separate ownership of the send, receive and sent-history blocks.
    No allocation is required for a zero offset. -/
structure Storage {m : Bytes} {n : Nat} (q : Request) (h : Heap m n) : Prop where
  tx : send m q = 0 ∨ Owns h (send m q) 4080
  rx : receive m q = 0 ∨ Owns h (receive m q) 4080
  distinct : send m q ≠ 0 → send m q ≠ receive m q
  history : 0 < (ring m q).capacity →
    Owns h (ring m q).records (128 * (ring m q).capacity)
  separate : 0 < (ring m q).capacity →
    (ring m q).records ≠ send m q ∧ (ring m q).records ≠ receive m q

structure Recovery (m : Bytes) (n : Nat) (q : Request) : Prop where
  head : (ring m q).head < (ring m q).capacity ∨
    (ring m q).capacity = 0 ∧ (ring m q).head = 0
  count : (ring m q).count ≤ (ring m q).capacity
  bound : (ring m q).capacity ≤ RingTidy.maximumCapacity
  /-- Even a zero-length span has an aligned state-relative base.
      A positive capacity instead derives this from allocator ownership. -/
  empty : (ring m q).capacity = 0 →
    (ring m q).records % 8 = 0 ∧ (ring m q).records ≤ n
  accounting : Accounting m q (ring m q)

structure Loan (m : Bytes) (n : Nat) (q : Request) extends Node m n q.connection where
  selection : q.space < 3
  storage : discarded m q = false → Storage q toNode.heap
  recovery : discarded m q = false → Recovery m n q

abbrev Input (mem : Bytes) (p : Buffers) :=
  Loan (stateBytes mem p) p.extent (decode (requestBytes mem p))

end Quic.DiscardSpace.Registered
