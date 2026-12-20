import Expected.QuicSpaceImages
import Proofs.QuicFramesOutNested
import Proofs.QuicFramesOutBranch
import Proofs.QuicStreamFreeRelease

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subvalid submem readsImage)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

inductive Later where
  | application
  | handshake

namespace Later

def call : Later → Call
  | .application => .appSpace
  | .handshake => .handshakeSpace

def value : Later → Address
  | .application => 2
  | .handshake => 1

def offset : Later → Address
  | .application => 1336
  | .handshake => 840

def keys (b : Buffers) : Later → UInt64
  | .application => b.appKeys
  | .handshake => b.handshakeKeys

def edge (k : Later) (p : Profile) :=
  (Space.Registered.incoming p)[match k with | .application => 21 | .handshake => 22]'(by
    cases k <;> cases p <;> decide)

def block (k : Later) (p : Profile) := (k.edge p).call ++ (k.edge p).continuation

theorem slice (k : Later) (p : Profile) :
    k.call.offset p + (k.block p).length ≤ (fetchImage p).length ∧
    0 < (k.block p).length ∧
    ((fetchImage p).drop (k.call.offset p)).take (k.block p).length = k.block p := by
  cases k <;> cases p <;> decide +kernel

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem linked (k : Later) (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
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
  exact (g.codeProtected (submem span src)).2.2.2.2 (submem g.spaceOutHit dst)

end Later

end Quic.FramesOut.Registered
