import Expected.QuicRecordAtContract
import Proofs.QuicOnAckSpaceLink
import Proofs.QuicOnAckFields
namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid submem readsImage)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def recordInOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 144
  | .linuxRV => 160
  | _ => 80

def recordIn (p : Profile) (b : Buffers) := cell p b (recordInOffset p)
def recordOut (p : Profile) (b : Buffers) := cell p b (recordInOffset p+8)

theorem Geometry.recordInHit (g : Geometry p b) : inside (b.scratch p) (recordIn p b) 8 :=
  g.frameWord (off := recordInOffset p) (by cases p <;> decide) (by decide)

theorem Geometry.recordOutHit (g : Geometry p b) : inside (b.scratch p) (recordOut p b) 8 :=
  g.frameWord (off := recordInOffset p+8) (by cases p <;> decide) (by decide)

theorem Geometry.recordSeparate (g : Geometry p b) :
    (Region.mk (recordOut p b) 8).Disjoint ⟨recordIn p b,8⟩ := by
  have a : (recordIn p b).toNat = (b.fp p).toNat + recordInOffset p :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid
      (d := recordInOffset p) (w := 8) (by change _ ≤ frame p; cases p <;> decide) (by decide)
  have z : (recordOut p b).toNat = (b.fp p).toNat + (recordInOffset p+8) :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid
      (d := recordInOffset p+8) (w := 8) (by change _ ≤ frame p; cases p <;> decide) (by decide)
  intro x hx hy
  simp only [Region.Contains,a,z] at hx hy
  omega

open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

def recordInput (b : Buffers) (m : Bytes) (i : Address) : RecordAt.Registered.Input :=
  ⟨wordAt m (b.connection+2192),wordAt m (b.connection+2200),wordAt m (b.connection+2208),i⟩

structure Scannable (b : Buffers) (m : Bytes) (i : Address) : Prop where
  layout : let x := recordInput b m i
           RecordAt.RingLayout x.ringBase x.head x.capacity i
  progress : i.toNat < (wordAt m (b.connection+2216)).toNat
  bounded : (wordAt m (b.connection+2216)).toNat ≤ (recordInput b m i).capacity.toNat

theorem Scannable.position (h : Scannable b m i) : RecordAt.Registered.Position (recordInput b m i) :=
  .scan _ h.progress h.bounded

theorem inputEq {v w x y a b c d : Address} (h : v = a) (j : w = b) (k : x = c) (l : y = d) :
    RecordAt.Registered.Input.mk v w x y = ⟨a,b,c,d⟩ := by rw [h,j,k,l]

theorem Geometry.recordConn (g : Geometry p b) :
    (Region.mk b.connection 2216).Valid ∧ b.connection.toNat%8 = 0 := by
  have ext := subvalid g.state g.connRegion
  have al := g.connAligned (d := 0) (by decide) (by decide)
  change b.connection.toNat + 2520 ≤ 2^64 at ext
  refine ⟨?_,by simpa using al⟩
  change b.connection.toNat + 2216 ≤ 2^64
  omega

theorem Geometry.outConn (g : Geometry p b) {i j : Nat} (hi : i < 8) (hj : j < 2216) :
    recordOut p b + BitVec.ofNat 64 i ≠ b.connection + BitVec.ofNat 64 j := by
  intro eq
  have hit := offset_in g.scratch g.recordOutHit hi
  rw [eq] at hit
  exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) _
    (Quic.HeapAlloc.Registered.offset_in g.state g.connRegion (show j < 2520 by omega))
    (submem (Geometry.scratchStack p b) hit)

theorem Geometry.outIndex (g : Geometry p b) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    recordOut p b + BitVec.ofNat 64 i ≠ recordIn p b + BitVec.ofNat 64 j := by
  intro eq
  have hit := Quic.HeapAlloc.Registered.offset_in (subvalid g.scratch g.recordOutHit)
    (show inside ⟨recordOut p b,8⟩ (recordOut p b) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rw [eq] at hit
  exact g.recordSeparate _ hit (Quic.HeapAlloc.Registered.offset_in (subvalid g.scratch g.recordInHit)
    (show inside ⟨recordIn p b,8⟩ (recordIn p b) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)

inductive Pass where
  | retire
  | growth

namespace Pass

def call : Pass → Call
  | .retire => .lookup
  | .growth => .rescan

def edge (k : Pass) (p : Profile) :=
  (RecordAt.Registered.incoming p)[match k with | .retire => 2 | .growth => 3]'(by cases k <;> cases p <;> decide)

def block (k : Pass) (p : Profile) := (k.edge p).call ++ (k.edge p).continuation

theorem slice (k : Pass) (p : Profile) :
    k.call.offset p + (k.block p).length ≤ (fetchImage p).length ∧
    0 < (k.block p).length ∧
    ((fetchImage p).drop (k.call.offset p)).take (k.block p).length = k.block p := by
  cases k <;> cases p <;> decide +kernel

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem linked (k : Pass) (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} (text : readsImage read b.entry (fetchImage p)) :
    let d := calls (k.call.index p)
    RecordAt.Registered.LinkedCall p d read ∧
    inside (b.code p) d.actualCall (RecordAt.Registered.callExtent p) ∧
    (Region.mk (recordOut p b) 8).Disjoint ⟨d.actualCall, RecordAt.Registered.callExtent p⟩ := by
  have pc : (callSite (k.call.index p)).edge.site = (callSite (k.call.index p)).entry +
      BitVec.ofNat 64 (k.edge p).offset := by cases k <;> cases p <;> rfl
  obtain ⟨entry,site,_⟩ := bound (k.call.index p)
  have span := inside_offset g.code (k.slice p).1 (k.slice p).2.1
  have width : RecordAt.Registered.callExtent p = (k.block p).length := by
    cases k <;> cases p <;> rfl
  dsimp only
  rw [width,k.call.atCall base placed bound]
  refine ⟨⟨k.edge p,List.getElem_mem _,?_,?_⟩,span,?_⟩
  · rw [entry];exact site.trans pc
  · rw [k.call.atCall base placed bound]
    exact text.part (k.slice p).1 (k.slice p).2.2
  intro v dst src
  exact (g.codeProtected (submem span src)).2 (submem g.recordOutHit dst)

end Pass
end Quic.OnAck.Registered
