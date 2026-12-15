import Reference.QuicStreamDropRx

namespace Quic.StreamDrop

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
export Quic.StreamDropRx (StreamSlot streamTableField streamCountField streamBytes nextOffset first)

def headField (stream : Nat) := stream + 72
def tailField (stream : Nat) := stream + 80
def lostField (stream : Nat) := stream + 128
def flagsField (stream : Nat) := stream + 48
def receiveDone (m : Bytes) (stream : Nat) : Bool :=
  (BitVec.ofNat 64 (readLE m (flagsField stream) 8)).getLsbD 8

/-- The ordered list represents exclusively owned send allocations.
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

/-- All send-side releases are performed in the original chain order.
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

def clearTail (stream : Nat) : Write := ⟨tailField stream, 8, 0⟩
def clearLost (stream : Nat) : Write := ⟨lostField stream, 8, 0⟩
def clear (stream : Nat) (m : Bytes) := (clearLost stream).apply ((clearTail stream).apply m)

/-- The send queue is always retired. The receive queue still belongs to a
    live receiver until SF_RX_DONE. Both traversals use the current allocator
    after every release, so coalescing may span the two sets of blocks. -/
def Result (n stream : Nat) (m : Bytes) (tx rx : List Nat) (final : Bytes) : Prop :=
  ∃ ws mid, Releases n stream m tx ws mid ∧ (∀ w ∈ ws, w.offset + w.width ≤ n) ∧
    (if receiveDone m stream then
      ∃ rs, StreamDropRx.Releases n stream (clear stream mid) rx rs final ∧
        ∀ w ∈ rs, w.offset + w.width ≤ n
     else final = clear stream mid)

def retired (m : Bytes) (stream : Nat) (tx rx : List Nat) :=
  tx ++ if receiveDone m stream then rx else []

end Quic.StreamDrop
