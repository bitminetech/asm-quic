import Reference.QuicHeapFree

namespace Quic.StreamDropRx

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock payloadOffset)

def streamTableField : Nat := 928
def streamCountField : Nat := 936
def streamBytes : Nat := 352
def headField (stream : Nat) : Nat := stream + 304
def nextOffset : Nat := 0

/-- Stream offsets are positions in the live state arena, relative to its
    base. The extent is supplied independently of the stored size. -/
structure StreamSlot {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (stream : Nat) : Prop where
  index : ∃ i < readLE mem streamCountField 8,
    stream = readLE mem streamTableField 8 + i * streamBytes
  outsideFixed : fixedBytes ≤ stream
  beforeHeap : stream + streamBytes ≤ heap.start
  aligned : stream % 8 = 0
  live : readLE mem (stream + 4) 4 = 1

def first (offsets : List Nat) : Nat := offsets.headD 0

/-- The ordered list represents exclusively owned receive allocations.
    Its nodup and allocation premises exclude cycles, aliases within the
    chain, and links to unallocated storage. Ownership by the caller
    excludes simultaneous aliases from other resources. -/
structure Chain {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    (stream : Nat) (offsets : List Nat) : Prop where
  distinct : offsets.Nodup
  head : readLE mem (headField stream) 8 = first offsets
  links : ∀ i off, offsets[i]? = some off →
    readLE mem (off + nextOffset) 8 = (offsets[i + 1]?).getD 0
  allocated : ∀ off ∈ offsets,
    ∃ block, allocatedBlock heap off = some block

def detach (stream : Nat) (rest : List Nat) : Write :=
  ⟨headField stream, 8, first rest⟩

/-- All receive-side releases are performed in the original chain order.
    The heap witness in each step describes bytes at that step, after
    advancing the stream head and before performing the release. -/
inductive Releases (extent stream : Nat) : Bytes → List Nat → List Write → Bytes → Prop where
  | empty (mem) : Releases extent stream mem [] [] mem
  | cons {mem off rest remaining final}
      (heap : Heap ((detach stream rest).apply mem) extent)
      (owned : ∃ b, allocatedBlock heap off = some b)
      (tail : Releases extent stream (Quic.HeapFree.after heap off) rest remaining final) :
      Releases extent stream mem (off :: rest)
        (detach stream rest :: (Quic.HeapFree.writes heap off ++ remaining)) final

def status : BitVec 64 := 0

end Quic.StreamDropRx
