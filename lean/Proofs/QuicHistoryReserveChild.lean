import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveLeases
import Proofs.QuicHistoryReserveBuffer
import Proofs.QuicHistoryReserveKeys

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Heap Bytes readLE)
attribute [local irreducible] readLE

def resumePC (b : Buffers) (p : Profile) (c : Child) :=
  Offset (Offset b.entry (branch p c).offset) p.callLength

def Buffers.allocArgs (b : Buffers) (p : Profile) : HeapAlloc.Registered.Buffers :=
  ⟨b.allocator,b.state,slot b p (argumentOffset p),slot b p (argumentOffset p+8),
    (b.stack p).base,resumePC b p .alloc,b.extent⟩

def Buffers.freeArgs (b : Buffers) (p : Profile) : HeapFree.Registered.Buffers :=
  ⟨b.release,b.state,slot b p (argumentOffset p+16),
    (b.stack p).base,resumePC b p .free,b.extent⟩

variable {read : Address → BitVec 8}

theorem allocPC (h : Loaded d.b d.load d.allocLoad d.freeLoad read) :
    d.allocLoad.actualCall = Offset d.b.entry (branch p .alloc).offset := by
  rw [(nestedPC h.origin h.allocation).1,h.pc];rfl

theorem freePC (h : Loaded d.b d.load d.allocLoad d.freeLoad read) :
    d.freeLoad.actualCall = Offset d.b.entry (branch p .free).offset := by
  rw [(nestedPC h.origin h.release).1,h.pc];rfl

theorem allocArgs (h : Loaded d.b d.load d.allocLoad d.freeLoad read) :
    d.allocBuffers = d.b.allocArgs p := by
  unfold Data.allocBuffers HeapAlloc.Registered.returnPC
  rw [allocPC (d := d) h];rfl

theorem freeArgs (h : Loaded d.b d.load d.allocLoad d.freeLoad read) :
    d.freeBuffers = d.b.freeArgs p := by
  unfold Data.freeBuffers HeapFree.Registered.returnPC
  rw [freePC (d := d) h];rfl

theorem splitRegions (sep : r.Disjoint q) (hr : 0 < r.size) (hq : 0 < q.size) :
    r.base.toNat + r.size ≤ q.base.toNat ∨ q.base.toNat + q.size ≤ r.base.toNat := by
  by_cases h : r.base.toNat ≤ q.base.toNat
  · have x := fun z => sep q.base ⟨h,z⟩ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right hq⟩
    exact Or.inl (Nat.le_of_not_gt x)
  · have x := fun z => sep r.base ⟨Nat.le_refl _,Nat.lt_add_of_pos_right hr⟩
      ⟨Nat.le_of_not_ge h,z⟩
    exact Or.inr (Nat.le_of_not_gt x)

theorem extentPos (d : Data p) : 0 < d.b.extent := by
  rw [d.valid.size]
  have h : d.a.connection.start + d.a.connection.bytes ≤ d.a.bytes := d.l.admitted.2.2.2.1
  rw [d.l.connSize] at h
  omega

variable {m : Bytes} {base want order : Nat}

theorem allocationInput (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    (state : Matches m d.b.ram d.a.readByte)
    (rq : HeapAlloc.Registered.requestWord m d.allocBuffers = requestBytes d.a) :
    Nonempty (Heap (HeapAlloc.Registered.stateBytes m d.allocBuffers) d.allocBuffers.extent) ∧
    HeapAlloc.Registered.publicKey m d.allocBuffers = d.key.alloc (d.key.b.allocArgs p) ∧
    readLE (HeapAlloc.Registered.outputBytes m d.allocBuffers) d.allocBuffers.payload.toNat 8 =
      (response d.a).payload ∧
    Matches (HeapAlloc.Registered.outputBytes m d.allocBuffers) d.b.ram
      ((response d.a).after d.a.readByte) := by
  have a := argBounds p
  have pl := slotWithin d (i := argumentOffset p+8) (by omega)
  have sep := splitRegions (pl.right d.valid.separated.2.1) (extentPos d) (by exact Nat.zero_lt_succ _)
  have view : ∀ i < d.a.bytes, HeapAlloc.Registered.stateBytes m d.allocBuffers i = d.a.readByte i := by
    intro i hi
    exact state i (show i < d.b.extent by rwa [d.valid.size])
  refine ⟨?_,?_,reserveBuffer (p := d.allocBuffers) (u := m) d.l d.valid.size state rq sep.symm⟩
  · change Nonempty (Heap _ d.b.extent)
    rw [d.valid.size]
    exact ⟨StreamDropRx.viewHeap d.l.resources.heap view⟩
  · rw [show d.key.b.allocArgs p = d.allocBuffers from (allocArgs (d := d) h).symm]
    exact allocKey d.l view rq

theorem releaseInput (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    (ok : selection d.l.resources = some (want,order,base))
    (state : Matches m d.b.ram (acquired d.a d.l.cap base want))
    (rq : HeapFree.Registered.offsetWord m d.freeBuffers = payload d.a.historyBlock) :
    ∃ heap : Heap (HeapFree.Registered.stateBytes m d.freeBuffers) d.freeBuffers.extent,
      HeapFree.Registered.validOffset m d.freeBuffers heap ∧
      HeapFree.Registered.publicKey m d.freeBuffers heap =
        d.key.free (d.key.b.freeArgs p) base want order ∧
      Matches (HeapFree.Registered.outputBytes m d.freeBuffers heap) d.b.ram
        (replacement d.l ok).bytes := by
  obtain ⟨heap,good,after,blocks,lists,start,top⟩ :=
    oldBuffer (p := d.freeBuffers) (u := m) d.l ok d.valid.size state rq
  refine ⟨heap,good,?_,after⟩
  rw [show d.key.b.freeArgs p = d.freeBuffers from (freeArgs (d := d) h).symm]
  exact freeKey d.l ok heap rq blocks lists start top


end Quic.HistoryReserve.Registered
