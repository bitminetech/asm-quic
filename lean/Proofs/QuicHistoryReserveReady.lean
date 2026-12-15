import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveTraces

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Heap Bytes)
open Quic.HeapFree.Registered (validOffset offsetWord outputBytes)
variable {m : Bytes} {base want order : Nat}

def ReleaseReady (d : Data p) (ok : selection d.l.resources = some (want,order,base))
    (m : Bytes) (b : HeapFree.Registered.Buffers) :=
  ∃ h : Heap (HeapFree.Registered.stateBytes m b) b.extent,
    validOffset m b h ∧
    HeapFree.Registered.publicKey m b h = d.key.free (d.key.b.freeArgs p) base want order ∧
    Matches (outputBytes m b h) d.b.ram (replacement d.l ok).bytes ∧
    ∀ i, ¬ (d.b.state.toNat ≤ i ∧ i < d.b.state.toNat + d.b.extent) → outputBytes m b h i = m i

theorem releaseReady {read : Address → BitVec 8} (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    (ok : selection d.l.resources = some (want,order,base))
    (state : Matches m d.b.ram (acquired d.a d.l.cap base want))
    (rq : offsetWord m d.freeBuffers = payload d.a.historyBlock)
    {b : HeapFree.Registered.Buffers} (args : b = d.freeBuffers) :
    ReleaseReady d ok m b := by
  subst b
  obtain ⟨heap,v,key,output⟩ := releaseInput (d := d) h ok state rq
  exact ⟨heap,v,key,output,fun _ outside => if_neg outside⟩


end Quic.HistoryReserve.Registered
