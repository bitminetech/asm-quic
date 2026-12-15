import Proofs.QuicStreamDropX86Release

namespace Quic.StreamDrop.X86_64

open Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (Heap Bytes Block)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec after coalesce)
open Quic.HeapFree.Registered (Event)

open Quic.StreamDropRx (released releasedList released_mem)

structure Topology {m m' : Bytes} {n : Nat} (h : Heap m n) (h' : Heap m' n) : Prop where
  start : h.start = h'.start
  top : h.top = h'.top
  blocks : ∀ b, b ∈ h.blocks ↔ b ∈ h'.blocks
  lists : h.freeList = h'.freeList

theorem Topology.detach {m m' : Bytes} {n stream : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') (slot : StreamSlot h stream) (slot' : StreamSlot h' stream) (tail : List Nat) :
    Topology (heapAfterDetach h slot tail) (heapAfterDetach h' slot' tail) :=
  ⟨same.start, same.top, same.blocks, same.lists⟩

theorem Topology.anchor {m m' : Bytes} {n off : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') {b b' : Block}
    (pick : allocatedBlock h off = some b) (pick' : allocatedBlock h' off = some b') : b = b' := by
  obtain ⟨mem, _, ptr⟩ := allocatedBlock_spec pick
  obtain ⟨mem', _, ptr'⟩ := allocatedBlock_spec pick'
  have offEq : b.offset = b'.offset := by
    rw [← same.start] at ptr'
    unfold Quic.HeapFree.payloadOffset at ptr ptr'
    omega
  exact Quic.HeapFree.X86_64.header_unique h mem ((same.blocks b').mpr mem') offEq

theorem Topology.release {m m' : Bytes} {n off : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') {b : Block}
    (pick : allocatedBlock h off = some b) (pick' : allocatedBlock h' off = some b) :
    Topology (heapAfterRelease h pick) (heapAfterRelease h' pick') := by
  let r := coalesce h (h.top - b.order) b.offset b.order
  let r' := coalesce h' (h'.top - b.order) b.offset b.order
  have runs : r = r' := by
    unfold r r'
    rw [same.top]
    exact Quic.HeapFree.X86_64.coalesce_topology h h' same.blocks _ _ _
  refine ⟨same.start, same.top, ?_, ?_⟩
  · intro a
    change a ∈ released r b h.blocks ↔ a ∈ released r' b h'.blocks
    rw [← runs, released_mem h.uniqueBlock, released_mem h'.uniqueBlock, same.blocks]
  · change releasedList r h.freeList = releasedList r' h'.freeList
    rw [runs, same.lists]

theorem Topology.releaseTrace {m m' : Bytes} {n : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') (p : Quic.HeapFree.Registered.Buffers) (b : Block) :
    Quic.HeapFree.X86_64.releaseTrace p h b = Quic.HeapFree.X86_64.releaseTrace p h' b := by
  unfold Quic.HeapFree.X86_64.releaseTrace
  simp only [same.start, same.top, same.lists,
    Quic.HeapFree.X86_64.loop_topology _ _ _ same.blocks, Quic.HeapFree.X86_64.coalesce_topology h h' same.blocks]

-- Every address in an iteration is fixed by the public pointers,
-- stream position, send-chain offsets and allocator topology.
def traceBuffers (p : Buffers) : Quic.HeapFree.Registered.Buffers :=
  ⟨p.heapEntry, p.state, nestedOffset p, frame p, addr p.entry 60, p.extent⟩

def continuedTrace (p : Buffers) : List Event := [⟨addr p.entry 60, 2, []⟩]

inductive Canonical (p : Buffers) (stream : Nat) :
    {m : Bytes} → Heap m p.extent → List Nat → List Event → Prop where
  | empty {m : Bytes} (h : Heap m p.extent) :
      Canonical p stream h [] (testTrace p stream)
  | cons {m : Bytes} {h : Heap m p.extent} (slot : StreamSlot h stream)
      {off : Nat} {rest : List Nat} {tail : List Event} {b : Block}
      (pick : allocatedBlock (heapAfterDetach h slot rest) off = some b)
      (next : Canonical p stream (heapAfterRelease (heapAfterDetach h slot rest) pick) rest tail) :
      Canonical p stream h (off :: rest)
        (testTrace p stream ++ updateReadTrace p off ++ updateStoreTrace p stream ++
          (Quic.HeapFree.X86_64.releaseTrace (traceBuffers p) (heapAfterDetach h slot rest) b ++
            continuedTrace p) ++ tail)

theorem Canonical.unique {p : Buffers} {stream : Nat} {m m' : Bytes} {h : Heap m p.extent}
    {h' : Heap m' p.extent} {os : List Nat} {left right : List Event}
    (a : Canonical p stream h os left) (b : Canonical p stream h' os right)
    (same : Topology h h') : left = right := by
  induction a generalizing m' right with
  | empty h =>
    cases b
    rfl
  | @cons m h slot off rest pending block pick tail ih =>
    cases b with
    | @cons _ _ slot' _ _ _ block' pick' tail' =>
      have det := same.detach slot slot' rest
      have hit := det.anchor pick pick'
      subst block'
      have release := det.release pick pick'
      have eqTail := ih tail' release
      have matched := det.releaseTrace (traceBuffers p) block
      rw [matched, eqTail]

end Quic.StreamDrop.X86_64
