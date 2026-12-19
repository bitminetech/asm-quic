import Proofs.QuicTPReadNested
import Proofs.QuicTPReadSite

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def decoderNumber : ReadKind → Nat
  | .tag => 0
  | .size => 1
  | .integer => 2

def leafSite (p : Profile) (k : ReadKind) :=
  (Vget.Registered.incoming p)[decoderNumber k]'(by cases p <;> cases k <;> decide)

def leafSpan (p : Profile) (k : ReadKind) :=
  (leafSite p k).call ++ (leafSite p k).continuation

def leafCall (p : Profile) (k : ReadKind) : Site p :=
  ⟨decoderNumber k,by cases p <;> cases k <;> decide⟩

def leafOffset (p : Profile) (k : ReadKind) :=
  ((callSite (leafCall p k)).edge.site - (linkMap p).entry).toNat

theorem leafFacts (p : Profile) (k : ReadKind) :
    (callSite (leafCall p k)).edge.site =
      relativeAddress (callSite (leafCall p k)).entry (leafSite p k).offset ∧
    (callSite (leafCall p k)).edge.site =
      relativeAddress (linkMap p).entry (leafOffset p k) ∧
    0 < (leafSpan p k).length ∧
    leafOffset p k + (leafSpan p k).length ≤ (fetchImage p).length ∧
    ((fetchImage p).drop (leafOffset p k)).take (leafSpan p k).length = leafSpan p k := by
  cases p <;> cases k <;> decide +kernel

theorem decoderBinding {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p}
    {read : Address → BitVec 8} (k : ReadKind) (g : Geometry p b)
    (entry : l.linkedEntry = (linkMap p).entry) (link : Resolved l calls)
    (located : Located l calls b) (text : readsImage read b.entry (fetchImage p)) :
    Vget.Registered.LinkedCall p (calls (leafCall p k)) read (arg p b 16) := by
  let d := calls (leafCall p k)
  obtain ⟨rel,off,pos,fit,bytes⟩ := leafFacts p k
  have edge := link (leafCall p k)
  have site : d.linkedCall = relativeAddress d.linkedEntry (leafSite p k).offset := by
    rw [show d.linkedCall = _ from edge.2.1,show d.linkedEntry = _ from edge.1]
    exact rel
  have actual : d.actualCall = b.entry + BitVec.ofNat 64 (leafOffset p k) := by
    rw [d.callIdentity,show d.linkedCall = _ from edge.2.1,show d.slide = _ from edge.2.2,off,
      relativeAddress,located.entry,l.entryIdentity,entry,BitVec.add_assoc,BitVec.add_comm _ l.slide,BitVec.add_assoc]
  have access : inside (b.code p) d.actualCall (leafSpan p k).length := by
    rw [actual]
    exact inside_offset g.code fit pos
  refine ⟨leafSite p k,List.getElem_mem _,site,?_,subvalid g.code access,?_,?_⟩
  · have dest := d.linkedTarget
    rw [site,relativeAddress] at dest
    change d.displacement = _
    bv_omega
  · intro i hi j hj eq
    have dest := offset_in g.code access hj
    have data := offset_in g.scratch g.decoderOutput hi
    change (b.scratch p).Contains (relativeAddress (arg p b 16) i) at data
    rw [eq] at data
    exact (g.codeProtected dest).2 data
  · intro i hi
    change read (relativeAddress d.actualCall i) = (leafSpan p k)[i].toBitVec
    change i < (leafSpan p k).length at hi
    rw [relativeAddress,actual,BitVec.add_assoc,← BitVec.ofNat_add,text _ (by omega)]
    have eq : ((fetchImage p).drop (leafOffset p k)).take (leafSpan p k).length = leafSpan p k := bytes
    have hit := List.getElem_of_eq eq.symm hi
    rw [List.getElem_take,List.getElem_drop] at hit
    exact congrArg UInt8.toBitVec hit.symm

end Quic.TPRead.Registered
