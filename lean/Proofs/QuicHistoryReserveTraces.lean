import Proofs.QuicHeapAllocSimulation
import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveChild

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Heap Bytes readLE)
attribute [local irreducible] readLE HeapAlloc.select

theorem pickActual {m : Bytes}
    (state : Matches m d.b.ram d.a.readByte)
    (rq : HeapAlloc.Registered.requestWord m d.allocBuffers = requestBytes d.a) :
    HeapAlloc.select (HeapAlloc.Registered.stateBytes m d.allocBuffers)
      (readLE (HeapAlloc.Registered.stateBytes m d.allocBuffers) HeapAlloc.heapSizeField 8)
      (HeapAlloc.Registered.requestWord m d.allocBuffers) = d.key.pick := by
  have view : ∀ i < d.a.bytes, HeapAlloc.Registered.stateBytes m d.allocBuffers i = d.a.readByte i := by
    intro i hi
    exact state i (show i < d.b.extent by rwa [d.valid.size])
  have size := (StreamDropRx.viewHeap d.l.resources.heap view).size
  unfold Data.key
  rw [rq,size,publicSelection,HeapAlloc.Registered.select_congr (headView d.l.resources.heap view)]
  rfl

namespace AllocTrace
open Quic.HeapAlloc.Registered

def trace (rv : Bool) (p : Profile) (k : Registered.Public) :=
  record rv (k.b.allocArgs p) (decision (k.alloc (k.b.allocArgs p)) k.pick)

theorem actual (rv : Bool) {m : Bytes} {read : Address → BitVec 8}
    (entry : Registered.Loaded d.b d.load d.allocLoad d.freeLoad read)
    (state : Matches m d.b.ram d.a.readByte)
    (rq : requestWord m d.allocBuffers = requestBytes d.a) :
    record rv d.allocBuffers (route m d.allocBuffers) = trace rv p d.key := by
  have key := (allocationInput (d := d) entry state rq).2.1
  unfold trace route packed
  rw [key,pickActual (d := d) state rq]
  exact congrArg (fun b => record rv b _) (allocArgs (d := d) entry)

theorem scope {rv : Bool} {m : Bytes} {b : HeapAlloc.Registered.Buffers}
    (heap : Heap (HeapAlloc.Registered.stateBytes m b) b.extent)
    (lease : Leases b (textBytes rv) (stackBytes rv))
    (code : ∀ e ∈ record rv b (route m b), inside ⟨b.entry,textBytes rv⟩ e.pc e.width) :
    (∀ e ∈ record rv b (route m b), permitted b (textBytes rv) (stackBytes rv) e) ∧
      (record rv b (route m b)).length ≤ 1400 := by
  have h := route_valid heap
  refine ⟨?_,Nat.le_trans (record_length _ _ _) h.2⟩
  intro e he
  refine ⟨code e he,?_⟩
  cases dataEq : e.data with
  | none => trivial
  | some op =>
    have mem := List.mem_filterMap.mpr ⟨e,he,dataEq⟩
    obtain ⟨kind,addr,width⟩ := op
    cases kind <;> exact h.1.data lease _ mem

end AllocTrace

namespace FreeTrace

open Quic.HeapFree.Registered

abbrev Events := List HeapFree.Registered.Event
abbrev Schedule := {m : Bytes} → (b : HeapFree.Registered.Buffers) →
  Heap (HeapFree.Registered.stateBytes m b) b.extent → Events

def Observed (f : Schedule) (k : HeapFree.Registered.Public) (es : Events) : Prop :=
  ∃ (m : Bytes) (b : HeapFree.Registered.Buffers) (h : Heap (HeapFree.Registered.stateBytes m b) b.extent),
    validOffset m b h ∧ HeapFree.Registered.publicKey m b h = k ∧ f b h = es

/-- A trace is selected only from valid releases with exactly the given public
key. The uniqueness proof below makes the choice of representative immaterial. -/
noncomputable def trace (f : Schedule) (k : HeapFree.Registered.Public) : Events := by
  classical
  exact if h : ∃ es, Observed f k es then Classical.choose h else []

theorem actual (f : Schedule)
    (same : ∀ {m m' : Bytes} {b b' : HeapFree.Registered.Buffers}
      {h : Heap (HeapFree.Registered.stateBytes m b) b.extent} {h' : Heap (HeapFree.Registered.stateBytes m' b') b'.extent},
      validOffset m b h → validOffset m' b' h' →
      HeapFree.Registered.publicKey m b h = HeapFree.Registered.publicKey m' b' h' → f b h = f b' h')
    {m : Bytes} {b : HeapFree.Registered.Buffers} {h : Heap (HeapFree.Registered.stateBytes m b) b.extent}
    {k : HeapFree.Registered.Public} (v : validOffset m b h)
    (key : HeapFree.Registered.publicKey m b h = k) :
    f b h = trace f k := by
  classical
  have hit : ∃ es, Observed f k es := ⟨_,m,b,h,v,key,rfl⟩
  rw [trace,dif_pos hit]
  obtain ⟨m',b',h',v',key',spec⟩ := Classical.choose_spec hit
  exact (same v v' (key.trans key'.symm)).trans spec

end FreeTrace


end Quic.HistoryReserve.Registered
