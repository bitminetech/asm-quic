import Reference.QuicHeapAlloc

namespace Quic.HeapFree

open Quic.HeapAlloc

/-- The payload offset is relative to the state base. -/
def payloadOffset (start offset : Nat) : Nat := start + offset + headerBytes

def allocatedBlock {mem : Bytes} {extent : Nat}
    (heap : Heap mem extent) (payload : Nat) : Option Block :=
  heap.blocks.find? fun block =>
    !block.free && payload == payloadOffset heap.start block.offset

def buddyOffset (offset order : Nat) : Nat :=
  if (offset / blockBytes order) % 2 = 0
  then offset + blockBytes order
  else offset - blockBytes order

structure Merge where
  order : Nat
  removed : Nat
  deriving DecidableEq

structure Release where
  offset : Nat
  order : Nat
  merges : List Merge
  deriving DecidableEq

/-- Search the partition for equal-sized free buddies. Each successful merge
    rises by one order. The original partition suffices because all previously
    removed buddies have smaller orders. -/
def coalesce {mem : Bytes} {extent : Nat} (heap : Heap mem extent) :
    Nat → Nat → Nat → Release
  | 0, offset, order => ⟨offset, order, []⟩
  | fuel + 1, offset, order =>
    let buddy := buddyOffset offset order
    if heap.blocks.contains ⟨buddy, order, true⟩ then
      let result := coalesce heap fuel (min offset buddy) (order + 1)
      { result with merges := ⟨order, buddy⟩ :: result.merges }
    else ⟨offset, order, []⟩

/-- Split the free-list sequence at its unique occurrence of the removed
    offset. The last element of the prefix is the predecessor. -/
def neighbors (blocks : List Nat) (offset : Nat) :
    Option Nat × Option Nat :=
  let preceding := blocks.takeWhile (· != offset)
  let suffix := blocks.drop (preceding.length + 1)
  (preceding.getLast?, suffix.head?)

def unlink (start : Nat) (order : Nat) (blocks : List Nat) (offset : Nat) :
    List Write :=
  let (prev, next) := neighbors blocks offset
  [⟨prev.elim (headField order) (fun p => start + p + 8), 8, link next⟩] ++
  (next.toList.map fun n => ⟨start + n + 16, 8, link prev⟩) ++
  [⟨start + offset + 4, 4, 0⟩]

def push (start : Nat) (blocks : List Nat) (offset order : Nat) : List Write :=
  let head := blocks.head?
  [⟨start + offset, 4, order⟩, ⟨start + offset + 4, 4, 1⟩,
   ⟨start + offset + 8, 8, link head⟩, ⟨start + offset + 16, 8, noBlock⟩] ++
  (head.toList.map fun n => ⟨start + n + 16, 8, offset⟩) ++
  [⟨headField order, 8, offset⟩]

def writes {mem : Bytes} {extent : Nat} (heap : Heap mem extent) (payload : Nat) :
    List Write :=
  if payload = 0 then [] else
  match allocatedBlock heap payload with
  | none => []
  | some block =>
    let release := coalesce heap (heap.top - block.order) block.offset block.order
    [⟨heapUsedField, 8, readLE mem heapUsedField 8 - blockBytes block.order⟩] ++
    (release.merges.flatMap fun merge =>
      unlink heap.start merge.order (heap.freeList merge.order) merge.removed) ++
    push heap.start (heap.freeList release.order) release.offset release.order

def after {mem : Bytes} {extent : Nat} (heap : Heap mem extent) (payload : Nat) : Bytes :=
  (writes heap payload).foldl (fun bytes write => write.apply bytes) mem

end Quic.HeapFree
