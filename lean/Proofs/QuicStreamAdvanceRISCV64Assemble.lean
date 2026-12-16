import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64BuildLog
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

set_option maxHeartbeats 380000

theorem planLog {profile : Quic.Put24.Contract.Profile} {mem u : Bytes} {a : Input mem p}
    {h : Heap (drained (offsetWord mem p) (stateBytes mem p)) p.extent}
    {k : Heap u p.extent} {x y : List Event} (plan : Plan a h k)
    {key : Nat} (eq : key = offsetWord mem p)
    {initial : Bytes} (init : initial = stateBytes mem p)
    {rs : List Interval} (shape : pending key initial = rs)
    (drain : DrainLog profile p key rs
      (frontier key initial) x)
    (queue : QueueLog p key h a.offsets
      (retirePrefix (StreamAcknowledged.drain (frontier (offsetWord mem p) (stateBytes mem p))
        (pending (offsetWord mem p) (stateBytes mem p))).1.toNat
        (readLE (stateBytes mem p) (baseField (offsetWord mem p)) 8)
        a.offsets (a.offsets.map (chunkSize (stateBytes mem p)))) y) :
    FullLog profile (publicKey a) (startTrace p ++ (x ++ (y ++
      (finishTrace p key (finSeen key u)
        (frontier key u).toNat (readLE u (writtenField key) 8) ++
        returnTrace p)))) := by
  subst rs key initial
  rw [plan.ack,plan.fin,plan.written]
  exact joinLog (g := a.heap) (fin := finSeen (offsetWord mem p) (stateBytes mem p))
    (written := readLE (stateBytes mem p) (writtenField (offsetWord mem p)) 8)
    (base := readLE (stateBytes mem p) (baseField (offsetWord mem p)) 8)
    (sizes := a.offsets.map (chunkSize (stateBytes mem p)))
    plan.start plan.top plan.blocks plan.lists drain queue

theorem total (entry : Ready l a) : ∃ es r, Completed l a es r := by
  have e := entry.loaded
  obtain ⟨d,srv⟩ := entry.services
  obtain ⟨h,u,k,plan⟩ := makePlan (p := buffers a) a.input
  obtain ⟨s1,h1,p1,c1,av1,v1⟩ := beginCall e srv
  obtain ⟨rs,shape⟩ : ∃ rs, pending (streamKey a) (arena a a.initial) = rs := ⟨_,rfl⟩
  have limit := sizeLimit a
  rw [shape] at limit
  obtain ⟨s2,x,h2,drain,p2,c2,_,v2⟩ := absorb e srv rs c1 p1 av1 v1 shape limit
  obtain ⟨s3,y,h3,queue,p3,c3,v3,b3⟩ := runQueue (d := d) e plan.path c2 p2 v2
  obtain ⟨s4,h4,p4,c4,v4⟩ := finishRun (d := d) e c3 p3 v3 b3
  obtain ⟨r,h5,pc,mem,status,abi⟩ := leave (d := d) e c4 p4
  have log := planLog (p := buffers a) (mem := bytes a a.initial) (a := a.input) plan
    (key := streamKey a) rfl (initial := arena a a.initial) rfl shape drain queue
  have final : View (buffers a) (arena a r) (finish (streamKey a) u) := by
    unfold arena
    rw [mem];exact v4
  have path := h1.append (h2.append (h3.append (h4.append h5)))
  exact ⟨_,r,path.scratch srv.registers,⟨rfl,path.checked.full srv e,pc⟩,status,abi,⟨d,srv,path.checked⟩,
    path.allowed,outside c4 mem,Plan.result (p := buffers a) plan final,log⟩

theorem arbitrary {r : Invocation × RAMMachine} {es : List Event}
    (entry : Ready l a) (provided : run l a es r) : Completed l a es r.2 := by
  obtain ⟨other,u,ok⟩ := total entry
  have ret := provided.2.2
  have back := ok.path.2.2
  have dest : (buffers a).ret = continuation l := buffer_return entry.loaded
  rw [← dest] at ret back
  obtain ⟨rfl,same⟩ := complete_unique entry.loaded.geometry
    provided.2.1 ok.path.2.1 ret back
  rw [same]
  exact ok

end Quic.StreamAdvance.RISCV64
