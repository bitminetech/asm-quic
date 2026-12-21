import Proofs.QuicStreamTellReheap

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

theorem releaseField (pick : allocatedBlock h off = some a) {d w : Nat}
    (field : d+w ≤ heapUsedField ∨ (fixedBytes ≤ d ∧ d+w ≤ h.start)) :
    readLE (localBytes b (freedMemory b h off)) d w = readLE (localBytes b m) d w := by
  rw [view_read (freedView b h off) (by
    have := h.containsHeap
    unfold heapUsedField fixedBytes at *
    omega)]
  apply HeapFree.read_unchanged
  intro edit hit
  rcases StreamDropRx.release_location h pick hit with small | ⟨_,_,_,large⟩
  · unfold HeapFree.WriteApart;omega
  · unfold StreamDropRx.InBlock at large
    have := h.containsHeap
    unfold heapUsedField fixedBytes HeapFree.WriteApart at *
    omega

/-- This relation keeps the directory, send head, and specified live blocks.
    It allows the allocator's representation and free lists to change. -/
structure Stable {b : Buffers} {m t : Bytes}
    (h : Heap (localBytes b m) b.extent) (k : Heap (localBytes b t) b.extent)
    (keep : Nat → Prop) : Prop where
  start : k.start = h.start
  field : ∀ d w, (d+w ≤ heapUsedField ∨ (fixedBytes ≤ d ∧ d+w ≤ h.start)) →
    (∀ i, d ≤ i → i < d+w → ¬ Editable b i) →
    readLE (localBytes b t) d w = readLE (localBytes b m) d w
  pick : ∀ addr c, keep addr → allocatedBlock h addr = some c → allocatedBlock k addr = some c
  block : ∀ addr c, keep addr → allocatedBlock h addr = some c →
    ∀ d w, addr ≤ d → d+w+headerBytes ≤ addr+blockBytes c.order →
      readLE (localBytes b t) d w = readLE (localBytes b m) d w

variable {keep : Nat → Prop}

theorem allocationBounds {addr : Nat} {c : Block} (old : allocatedBlock h addr = some c)
    {d w : Nat} (lo : addr ≤ d) (hi : d+w+headerBytes ≤ addr+blockBytes c.order) :
    h.start ≤ d ∧ d+w ≤ b.extent := by
  obtain ⟨mem,_,eq⟩ := allocatedBlock_spec old
  have := (h.headers c mem).2.2.2.1
  have := h.containsHeap
  unfold payloadOffset at eq
  omega

theorem Edits.stable (e : Edits b m t) (g : Geometry p b)
    (slot : b.layout.stream+352 ≤ h.start) (keep : Nat → Prop) :
    Stable h (e.heap g h slot) keep := by
  refine ⟨rfl,?_,fun _ _ _ hit => hit,?_⟩
  · intro d w bound outside
    apply e.read _ outside
    have := h.containsHeap
    unfold heapUsedField fixedBytes at *
    omega
  · intro addr c _ old d w lo hi
    obtain ⟨inside,fit⟩ := allocationBounds old lo hi
    exact e.heapRead (h := h) g slot fit (.inr inside)

theorem Stable.release (e : Edits b m t) (g : Geometry p b)
    (slot : b.layout.stream+352 ≤ h.start)
    (pick : allocatedBlock (e.heap g h slot) off = some a) :
    Stable h (nextHeap (e.heap g h slot) pick) (fun addr => addr ≠ off) := by
  have step := e.stable (h := h) g slot (fun addr => addr ≠ off)
  refine ⟨rfl,?_,fun _ _ away old => nextHeap.pick pick old away,?_⟩
  · intro d w bound outside
    exact (releaseField pick bound).trans (step.field d w bound outside)
  · intro addr c away old d w lo hi
    obtain ⟨inside,fit⟩ := allocationBounds old lo hi
    have prior : allocatedBlock (e.heap g h slot) addr = some c := old
    obtain ⟨mem,live,pos⟩ := allocatedBlock_spec prior
    have different : c ≠ a := by
      intro eq
      subst c
      exact away (pos.trans (allocatedBlock_spec pick).2.2.symm)
    refine Eq.trans ?_ (step.block addr c away old d w lo hi)
    rw [view_read (freedView b (e.heap g h slot) off) fit]
    exact release_preserves_other_block _ pick mem live different d w
      (by unfold payloadOffset at pos;omega)

end Quic.StreamTell.Registered
