import Proofs.QuicTPReadNested
import Proofs.QuicFrameAckSingleSlots
import Expected.QuicVgetContract

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.TPRead.Registered (readsImage)
open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def arg (p : Profile) (b : Buffers) (off : Nat) := relativeAddress (b.slot p) off

def leafSite (p : Profile) :=
  (Vget.Registered.incoming p)[12]'(by cases p <;> decide)

def leafSpan (p : Profile) :=
  (leafSite p).call ++ (leafSite p).continuation

def leafCall (p : Profile) : Site p := Call.first.index p

def leafOffset (p : Profile) :=
  ((callSite (leafCall p)).edge.site - (linkMap p).entry).toNat

theorem leafFacts (p : Profile) :
    (callSite (leafCall p)).edge.site =
      relativeAddress (callSite (leafCall p)).entry (leafSite p).offset ∧
    (callSite (leafCall p)).edge.site =
      relativeAddress (linkMap p).entry (leafOffset p) ∧
    0 < (leafSpan p).length ∧
    leafOffset p + (leafSpan p).length ≤ (fetchImage p).length ∧
    ((fetchImage p).drop (leafOffset p)).take (leafSpan p).length = leafSpan p := by
  cases p <;> decide +kernel

theorem singleBinding {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p}
    {read : Address → BitVec 8} (g : Geometry p b)
    (entry : l.linkedEntry = (linkMap p).entry) (link : Resolved l calls)
    (located : Located l calls b) (text : readsImage read b.entry (fetchImage p)) :
    Vget.Registered.LinkedCall p (calls (leafCall p)) read (arg p b 16) := by
  let d := calls (leafCall p)
  obtain ⟨rel,off,pos,fit,bytes⟩ := leafFacts p
  have edge := link (leafCall p)
  have site : d.linkedCall = relativeAddress d.linkedEntry (leafSite p).offset := by
    rw [show d.linkedCall = _ from edge.2.1,show d.linkedEntry = _ from edge.1]
    exact rel
  have actual : d.actualCall = b.entry + BitVec.ofNat 64 (leafOffset p) := by
    rw [d.callIdentity,show d.linkedCall = _ from edge.2.1,show d.slide = _ from edge.2.2,off,
      relativeAddress,located.entry,l.entryIdentity,entry,BitVec.add_assoc,BitVec.add_comm _ l.slide,BitVec.add_assoc]
  have access : inside (b.code p) d.actualCall (leafSpan p).length := by
    rw [actual]
    exact inside_offset g.code fit pos
  refine ⟨leafSite p,List.getElem_mem _,site,?_,subvalid g.code access,?_,?_⟩
  · have dest := d.linkedTarget
    rw [site,relativeAddress] at dest
    change d.displacement = _
    bv_omega
  · intro i hi j hj eq
    have dest := offset_in g.code access hj
    have data := offset_in g.scratch g.decoderOutput hi
    change (b.scratch p).Contains (relativeAddress (arg p b 16) i) at data
    rw [eq] at data
    exact (g.codeProtected dest) _ (by simp) data
  · intro i hi
    change read (relativeAddress d.actualCall i) = (leafSpan p)[i].toBitVec
    change i < (leafSpan p).length at hi
    rw [relativeAddress,actual,BitVec.add_assoc,← BitVec.ofNat_add,text _ (by omega)]
    have eq : ((fetchImage p).drop (leafOffset p)).take (leafSpan p).length = leafSpan p := bytes
    have hit := List.getElem_of_eq eq.symm hi
    rw [List.getElem_take,List.getElem_drop] at hit
    exact congrArg UInt8.toBitVec hit.symm

end Quic.FrameAck.Registered
