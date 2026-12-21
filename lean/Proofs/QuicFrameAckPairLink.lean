import Proofs.QuicFrameAckClip
import Expected.QuicV2Baseline
import Proofs.QuicV2Reference

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.TPRead.Registered (readsImage)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.HeapFree.Registered (inside)
open Quic.Vget (relativeAddress)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

namespace PairCall

def site (p : Profile) : Site p := Call.extra.index p
def edge (p : Profile) := (V2.Linked.sites p).incoming[4]'(by cases p <;> decide)
def off (p : Profile) := Call.extra.offset p - (edge p).setup.length
def span (p : Profile) := (edge p).setup ++ (edge p).bytes ++ (edge p).resumeBytes
def start (p : Profile) (b : Buffers) := b.entry + BitVec.ofNat 64 (off p)

theorem coordinates (p : Profile) :
    (callSite (site p)).entry = (V2.Linked.sites p).entry ∧
    (callSite (site p)).edge.site = (edge p).site ∧
    (V2.Linked.sites p).leaf = (callSite (leafCall p)).entry ∧
    (edge p).site + V2.Linked.displacement p (edge p).bytes = (V2.Linked.sites p).entry ∧
    (edge p).setup = (callSite (site p)).edge.setup ∧
    (edge p).bytes = (callSite (site p)).edge.call ∧
    (edge p).resumeBytes = (callSite (site p)).edge.resume := by
  cases p <;> decide +kernel

variable {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p}

theorem callerWindow (g : Geometry p b) {read : Address → BitVec 8}
    (image : readsImage read b.entry (fetchImage p)) :
    inside (b.code p) (start p b) (span p).length ∧ readsImage read (start p b) (span p) := by
  refine ⟨inside_offset g.code (d := off p) ?_ ?_,loadedWindow (d := off p) image ?_⟩
  · change off p + _ ≤ (fetchImage p).length
    cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel

theorem leaf (loc : Located l calls b) (bind : Resolved l calls) :
    V2.Linked.leaf (calls (site p)) = b.child .single := by
  have h : b.child .single = (calls (leafCall p)).actualEntry := Call.first.target loc
  rw [h,(calls _).entryIdentity,V2.Linked.leaf,(bind _).1,(bind _).2.2,(bind _).2.2,
    (coordinates p).2.2.1]

theorem resume (linked : l.linkedEntry = (linkMap p).entry)
    (loc : Located l calls b) (bind : Resolved l calls) :
    V2.Linked.resume (calls (site p)) = b.entry + BitVec.ofNat 64 (Call.extra.next p) :=
  Call.extra.afterCall linked loc bind

theorem base (linked : l.linkedEntry = (linkMap p).entry)
    (loc : Located l calls b) (bind : Resolved l calls) :
    (edge p).site + (calls (site p)).slide - BitVec.ofNat 64 (edge p).setup.length =
      start p b := by
  have call : (calls (site p)).actualCall = b.entry + BitVec.ofNat 64 (Call.extra.offset p) :=
    Call.extra.atCall linked loc bind
  rw [(calls _).callIdentity,(bind _).2.1,(coordinates p).2.1] at call
  rw [call,BitVec.sub_eq_add_neg,BitVec.add_assoc,start]
  cases p <;> rfl

def NoWrap (l : Load p) :=
  ∀ a ∈ [(V2.Linked.sites p).entry,(V2.Linked.sites p).leaf] ++
    ((V2.Linked.sites p).incoming ++ (V2.Linked.sites p).nested).flatMap (fun e => [e.site,e.resume]),
    ((a + l.slide).toNat : Int) = a.toNat + l.slide.toInt

theorem placement (bind : Resolved l calls) (ok : NoWrap l) :
    V2.Linked.Placement (calls (site p)) := by
  obtain ⟨entry,pos,slide⟩ := bind (site p)
  have code := coordinates p
  rw [code.1] at entry
  rw [code.2.1] at pos
  refine ⟨entry,⟨edge p,List.getElem_mem _,pos.symm,?_⟩,?_⟩
  · have target := (calls (site p)).linkedTarget
    rw [entry,pos] at target
    have disp := code.2.2.2.1
    bv_omega
  · rw [slide];exact ok

theorem result (wire : Wire) : V2.result (window .extra wire) = V2.result wire :=
  (V2.staged_eq_reference _).symm.trans (V2.frame_eq_reference wire)

end PairCall
end Quic.FrameAck.Registered
