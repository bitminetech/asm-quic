import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64BuildLog
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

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
    FullLog profile (publicKey a) (prologueTrace p ++ (x ++ (y ++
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

theorem totalWithMemory (entry : Ready l a) :
    ∃ es r, Completed l a es r ∧ MemoryFrame (allowed os (buffers a)) a.initial.mem r.mem := by
  have e := entry.loaded
  obtain ⟨d,srv⟩ := entry.services
  obtain ⟨h,u,k,plan⟩ := makePlan (p := buffers a) a.input
  obtain ⟨s1,h1,p1,c1,v1⟩ := beginCall e srv
  obtain ⟨rs,shape⟩ : ∃ rs, pending (streamKey a) (arena a a.initial) = rs := ⟨_,rfl⟩
  have limit := sizeLimit a
  rw [shape] at limit
  obtain ⟨s2,x,h2,drain,p2,c2,v2⟩ := absorb e srv rs c1 p1 v1 shape limit
  obtain ⟨s3,y,h3,queue,p3,c3,v3,b3⟩ := runQueue (d := d) e plan.path c2 p2 v2
  obtain ⟨s4,h4,p4,c4,v4⟩ := finishRun (d := d) e c3 p3 v3 b3
  obtain ⟨r,h5,pc,mem,status,abi⟩ := leave (d := d) e c4 p4
  have log := planLog (p := buffers a) (mem := bytes a.initial.mem) (a := a.input) plan
    (key := streamKey a) rfl (initial := arena a a.initial) rfl shape drain queue
  have final : View (buffers a) (arena a r) (finish (streamKey a) u) := by
    unfold arena
    rw [mem];exact v4
  have path := h1.append (h2.append (h3.append (h4.append h5)))
  refine ⟨_,r,⟨⟨path.checked.full srv e,pc⟩,status,abi,⟨d,srv,path.checked⟩,
    path.allowed,outside c4 (congrArg bytes mem),Plan.result (p := buffers a) plan final,log⟩,?_⟩
  rw [mem]; exact c4.memory

theorem total (entry : Ready l a) : ∃ es r, Completed l a es r := by
  obtain ⟨es,r,ran,_⟩ := totalWithMemory entry
  exact ⟨es,r,ran⟩

theorem arbitrary {r : State} {es : List Event}
    (entry : Ready l a) (provided : run l a es r) : Completed l a es r := by
  obtain ⟨other,u,ok⟩ := total entry
  have ret := provided.2
  have back := ok.path.2
  have dest : (buffers a).ret = continuation l := entry.loaded.returning
  rw [← dest] at ret back
  obtain ⟨rfl,same⟩ := complete_unique entry.loaded.geometry
    provided.1 ok.path.1 ret back
  rw [same]
  exact ok

end Quic.StreamAdvance.ARM64
