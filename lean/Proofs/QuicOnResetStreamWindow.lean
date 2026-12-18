import Proofs.QuicOnResetStreamRoom

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {l : Load p} {c : Calls p}

def dropOff : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 164
  | .linuxRV => 154
  | _ => 144

def dropEdge (p : Profile) : StreamDropRx.Registered.Edge :=
  (StreamDropRx.Registered.linkMap p).incoming[1]'(by cases p <;> decide)

def dropText (p : Profile) := (dropEdge p).call ++ (dropEdge p).next

theorem dropSiteEq (p : Profile) :
    (linkMap p).drop.site = (dropEdge p).site ∧
    (dropEdge p).site = (linkMap p).entry + BitVec.ofNat 64 (dropOff p) := by
  cases p <;> decide +kernel

theorem dropBytes (p : Profile) :
    dropOff p + (dropText p).length ≤ (fetchImage p).length ∧
    0 < (dropText p).length ∧
    dropText p = ((fetchImage p).drop (dropOff p)).take (dropText p).length := by
  cases p <;> decide +kernel

theorem dropCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.drop.actualCall = b.entry + BitVec.ofNat 64 (dropOff p) := by
  rw [c.drop.callIdentity,e.entry,l.entryIdentity,link,r.drop.2.1,r.drop.2.2,
    (dropSiteEq p).1,(dropSiteEq p).2]
  ac_rfl

theorem dropReturn (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    b.dropResume p = StreamDropRx.Registered.continuation c.drop := by
  rw [StreamDropRx.Registered.continuation,dropCall e r link,BitVec.add_assoc]
  cases p <;> rfl

theorem dropIncoming {read : Address → BitVec 8}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p)) :
    StreamDropRx.Registered.callerBinding c.drop (b.drop p) read := by
  have body : b.code p ∈ b.images p := List.mem_cons_self
  have callFit : inside (b.code p) c.drop.actualCall (dropText p).length := by
    rw [dropCall e r link]
    exact HeapAlloc.Registered.inside_offset g.code (dropBytes p).1 (dropBytes p).2.1
  refine ⟨r.drop.1,dropEdge p,List.getElem_mem _,
    r.drop.2.1.trans (dropSiteEq p).1,subvalid g.code callFit,?_,?_,?_⟩
  · exact fun x hx hy => g.stateApart (by simp [body]) x hx (submem callFit hy)
  · exact fun x hx hy => g.stackApart body x (submem g.dropRead hx) (submem callFit hy)
  · rw [dropCall e r link]
    exact imageWindow (d := dropOff p) (window := dropText p) image (dropBytes p).2.2

end Quic.OnResetStream.Registered
