import Proofs.QuicOnStopSendingRequest

namespace Quic.OnStopSending.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable {p : Profile} {b : Buffers} {l : Load p} {c : Calls p}

def dropEdge (p : Profile) :=
  (StreamDrop.Registered.linkMap p).incoming[1]'(by cases p <;> decide +kernel)

def dropSite (p : Profile) : Address × List UInt8 :=
  ((dropEdge p).2.site,(dropEdge p).2.call ++ (dropEdge p).2.next)

def dropOff (p : Profile) (op : Address × List UInt8) :=
  (op.1 - (linkMap p).entry).toNat

theorem dropBytes (p : Profile) :
    ∀ op ∈ dropSite p :: (dropEdge p).1,
      (linkMap p).entry + BitVec.ofNat 64 (dropOff p op) = op.1 ∧
      0 < op.2.length ∧ dropOff p op + op.2.length ≤ (fetchImage p).length ∧
      op.2 = ((fetchImage p).drop (dropOff p op)).take op.2.length := by
  cases p <;> decide +kernel

theorem dropSiteEq (p : Profile) : (linkMap p).drop.site = (dropEdge p).2.site := by
  cases p <;> decide +kernel

theorem dropAddress (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (op : Address × List UInt8)
    (mem : op ∈ dropSite p :: (dropEdge p).1) :
    op.1 + c.drop.slide = b.entry + BitVec.ofNat 64 (dropOff p op) := by
  rw [e.entry,l.entryIdentity,link,r.drop.2.2,BitVec.add_assoc,BitVec.add_comm l.slide,← BitVec.add_assoc,(dropBytes p op mem).1]

theorem dropReturn (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    b.dropResume p = StreamDrop.Registered.continuation c.drop := by
  have pos := dropAddress e r link (dropSite p) List.mem_cons_self
  change (dropEdge p).2.site + c.drop.slide = _ at pos
  unfold StreamDrop.Registered.continuation
  rw [c.drop.callIdentity,r.drop.2.1,dropSiteEq,pos,BitVec.add_assoc]
  cases p <;> rfl

theorem dropWindow {read : Address → BitVec 8}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p))
    (op : Address × List UInt8) (mem : op ∈ dropSite p :: (dropEdge p).1) :
    let v := op.1 + c.drop.slide
    let region := Region.mk v op.2.length
    region.Valid ∧ b.arena.Disjoint region ∧ (b.stack p).Disjoint region ∧ readsImage read v op.2 := by
  dsimp only
  rw [dropAddress e r link op mem]
  obtain ⟨_,pos,fit,bytes⟩ := dropBytes p op mem
  have hit : inside (b.code p) (b.entry + BitVec.ofNat 64 (dropOff p op)) op.2.length :=
    inside_offset g.code fit pos
  have h : b.code p ∈ b.images p := List.mem_cons_self
  exact ⟨subvalid g.code hit,fun x hx hy => g.stateApart (by simp [h] : b.code p ∈ _) x hx (submem hit hy),
    fun x hx hy => g.stackApart h x hx (submem hit hy),imageWindow image bytes⟩

theorem dropBinding {read : Address → BitVec 8}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p))
    (outer : ∀ x, ((b.drop p).stackRead p).Contains x → (b.stack p).Contains x)
    (inner : ∀ x, ((b.receiver p).stackRead p).Contains x → (b.stack p).Contains x) :
    StreamDrop.Registered.callerBinding c.drop (b.drop p) read ∧
      StreamDrop.Registered.Setup c.drop (b.drop p) read := by
  have member : dropEdge p ∈ (StreamDrop.Registered.linkMap p).incoming := List.getElem_mem _
  have eq := r.drop.2.1.trans (dropSiteEq p)
  refine ⟨⟨r.drop.1,dropEdge p,member,?_⟩,⟨dropEdge p,member,eq,?_⟩⟩
  · dsimp only
    rw [c.drop.callIdentity,eq]
    obtain ⟨valid,state,stack,code⟩ := dropWindow g e r link image (dropSite p) List.mem_cons_self
    exact ⟨rfl,valid,state,fun x hx hy => stack x (outer x hx) hy,code⟩
  · intro op ho
    obtain ⟨valid,state,stack,code⟩ := dropWindow g e r link image op (List.mem_cons_of_mem _ ho)
    exact ⟨valid,state,fun x hx hy => stack x (outer x hx) hy,
      fun x hx hy => stack x (inner x hx) hy,code⟩

end Quic.OnStopSending.Registered
