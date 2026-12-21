import Expected.QuicSpaceImages
import Proofs.QuicOnAckNested
import Proofs.QuicOnAckBranch
import Proofs.QuicStreamFreeRelease

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subvalid submem readsImage)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def spaceInOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 160
  | .linuxRV => 176
  | _ => 96

def spaceIn (p : Profile) (b : Buffers) := cell p b (spaceInOffset p)
def spaceOut (p : Profile) (b : Buffers) := cell p b (spaceInOffset p+8)

theorem Geometry.cellAlign (g : Geometry p b) {d : Nat}
    (fit : d+8 ≤ frame p) (al : d%8 = 0) : (cell p b d).toNat%8 = 0 := by
  have eq : (cell p b d).toNat = (b.fp p).toNat+d :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid fit (by decide)
  rw [eq,Nat.add_mod,al]
  have := g.fp_aligned
  omega

theorem Geometry.spaceInHit (g : Geometry p b) : inside (b.scratch p) (spaceIn p b) 8 :=
  g.frameWord (off := spaceInOffset p) (by cases p <;> decide) (by decide)

theorem Geometry.spaceOutHit (g : Geometry p b) : inside (b.scratch p) (spaceOut p b) 8 :=
  g.frameWord (off := spaceInOffset p+8) (by cases p <;> decide) (by decide)

theorem Geometry.spaceSeparate (g : Geometry p b) :
    (Region.mk (spaceOut p b) 8).Disjoint ⟨spaceIn p b,8⟩ := by
  have a : (spaceIn p b).toNat = (b.fp p).toNat + spaceInOffset p :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid
      (d := spaceInOffset p) (w := 8) (by change _ ≤ frame p; cases p <;> decide) (by decide)
  have z : (spaceOut p b).toNat = (b.fp p).toNat + (spaceInOffset p+8) :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid
      (d := spaceInOffset p+8) (w := 8) (by change _ ≤ frame p; cases p <;> decide) (by decide)
  intro x hx hy
  simp only [Region.Contains,a,z] at hx hy
  omega

inductive SpaceID where
  | initial
  | handshake
  | application
  | evidence

namespace SpaceID

def call : SpaceID → Call
  | .evidence => .evidence
  | _ => .choose

def value : SpaceID → Address
  | .initial => 0
  | .application => 2
  | .handshake | .evidence => 1

def offset : SpaceID → Address
  | .initial => 344
  | .application => 1336
  | .handshake | .evidence => 840

def edge (k : SpaceID) (p : Profile) :=
  (Space.Registered.incoming p)[match k with | .evidence => 6 | _ => 5]'(by cases k <;> cases p <;> decide)

def block (k : SpaceID) (p : Profile) := (k.edge p).call ++ (k.edge p).continuation

theorem slice (k : SpaceID) (p : Profile) :
    k.call.offset p + (k.block p).length ≤ (fetchImage p).length ∧
    0 < (k.block p).length ∧
    ((fetchImage p).drop (k.call.offset p)).take (k.block p).length = k.block p := by
  cases k <;> cases p <;> decide +kernel

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem linked (k : SpaceID) (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (text : readsImage read b.entry (fetchImage p))
    (permission : ∀ v n, inside (b.code p) v n → exec v n) :
    Space.Registered.LinkedCall p (calls (k.call.index p)) read exec (spaceOut p b) := by
  have dest : (callSite (k.call.index p)).entry = Space.Registered.linkedEntry p := by
    cases k <;> cases p <;> rfl
  have pc : (callSite (k.call.index p)).edge.site = Space.Registered.linkedEntry p +
      BitVec.ofNat 64 (k.edge p).offset := by cases k <;> cases p <;> rfl
  obtain ⟨entry,site,_⟩ := bound (k.call.index p)
  refine ⟨entry.trans dest,k.edge p,List.getElem_mem _,site.trans pc,?_⟩
  dsimp only
  rw [k.call.atCall base placed bound]
  have span := inside_offset g.code (k.slice p).1 (k.slice p).2.1
  refine ⟨subvalid g.code span,permission _ _ span,?_,text.part (k.slice p).1 (k.slice p).2.2⟩
  intro v dst src
  exact (g.codeProtected (submem span src)).2 (submem g.spaceOutHit dst)

end SpaceID

end Quic.OnAck.Registered
