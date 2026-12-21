import Proofs.QuicStreamTellEdits

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

open Quic.HeapAlloc (heapOffsetField heapSizeField headField head_fits)

theorem Edits.fixedRead (e : Edits b m t) (g : Geometry p b)
    (slot : b.layout.stream+352 ≤ h.start) {d w : Nat} (fit : d+w ≤ fixedBytes) :
    readLE (localBytes b t) d w = readLE (localBytes b m) d w :=
  e.heapRead (h := h) g slot (by have := h.containsHeap;omega) (.inl fit)

def Edits.heap (e : Edits b m t) (g : Geometry p b)
    (h : Heap (localBytes b m) b.extent) (slot : b.layout.stream+352 ≤ h.start) :
    Heap (localBytes b t) b.extent where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (e.fixedRead (h := h) g slot (d := 0) (w := 8) (by decide)).trans h.sizeWord
  startWord := (e.fixedRead (h := h) g slot (d := heapOffsetField) (w := 8) (by decide)).trans h.startWord
  size := (e.fixedRead (h := h) g slot (d := heapSizeField) (w := 8) (by decide)).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers a member := by
    obtain ⟨lo,hi,align,within,ord,free⟩ := h.headers a member
    have fit := (HeapFree.block_bounds h member).2
    refine ⟨lo,hi,align,within,?_,?_⟩
    · exact (e.heapRead (h := h) g slot (d := h.start+a.offset) (w := 4) (by omega) (.inr (by omega))).trans ord
    · exact (e.heapRead (h := h) g slot (d := h.start+a.offset+4) (w := 4) (by omega) (.inr (by omega))).trans free
  used := (e.fixedRead (h := h) g slot (d := heapUsedField) (w := 8) (by decide)).trans h.used
  listed := h.listed
  heads order bound := (e.fixedRead (h := h) g slot (head_fits bound)).trans (h.heads order bound)
  links order index off found := by
    have member := (h.listed order).2.2 off (List.mem_of_getElem? found)
    have fit := (HeapFree.block_bounds h member).2
    change h.start + off + 24 ≤ b.extent at fit
    exact ⟨(e.heapRead (h := h) g slot (d := h.start+off+8) (w := 8)
      (by omega) (.inr (by omega))).trans (h.links order index off found).1,
      (e.heapRead (h := h) g slot (d := h.start+off+16) (w := 8)
        (by omega) (.inr (by omega))).trans (h.links order index off found).2⟩

def nextHeap (h : Heap (localBytes b m) b.extent) (pick : allocatedBlock h off = some a) :
    Heap (localBytes b (freedMemory b h off)) b.extent :=
  StreamDropRx.viewHeap (heapAfterRelease h pick) (freedView b h off)

theorem nextHeap.pick (pick : allocatedBlock h off = some a)
    {addr : Nat} {c : Block} (old : allocatedBlock h addr = some c) (different : addr ≠ off) :
    allocatedBlock (nextHeap h pick) addr = some c := by
  obtain ⟨mem,live,ptr⟩ := allocatedBlock_spec old
  obtain ⟨d,found⟩ := (StreamDropRx.released_allocation h pick).mpr ⟨different,c,old⟩
  obtain ⟨now,alive,pos⟩ := allocatedBlock_spec found
  have member := ((StreamDropRx.released_allocated h.uniqueBlock
    (HeapFree.coalesce h (h.top-a.order) a.offset a.order) a d alive).mp now).1
  change addr = payloadOffset h.start d.offset at pos
  have eq := StreamFree.header_unique h member mem (by unfold payloadOffset at *;omega)
  rw [← eq]
  exact found

end Quic.StreamTell.Registered
