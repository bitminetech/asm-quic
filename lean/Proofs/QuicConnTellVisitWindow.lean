import Expected.QuicConnTellVisitCall
import Proofs.QuicConnTellHandleWindow

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (submem subvalid)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

theorem visitWindow (p : Profile) :
    let i := visitSite p
    let e := (StreamTell.Registered.linkMap p).incoming[0]'(by cases p <;> decide)
    (callSite i).kind = .streamTell ∧ (callSite i).entry = (StreamTell.Registered.linkMap p).entry ∧
    (callSite i).edge.site = e.site ∧ matchesSpan i e.setup.length (e.setup ++ e.call ++ e.resume) := by
  cases p <;> unfold matchesSpan <;> decide +kernel

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}
    {read : Address → BitVec 8} {exec : Address → Nat → Prop} {z : VisitLinks p}
    {prior : List Nat} {x : Stream} {xs : List Stream}

theorem VisitSpan.location (span : VisitSpan p b calls z) (loc : Located l calls b) :
    StreamTell.Registered.Located (calls (visitSite p)) z.calls (z.args b calls prior x xs) := by
  have entry := loc.child (visitSite p)
  rw [(visitWindow p).1] at entry
  exact ⟨entry,rfl,span.located⟩

theorem Located.visitPC (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) :
    (b.code p).Contains (visitReturn calls) := by
  have hit := loc.resume resolved base g (visitSite p)
  unfold inside at hit
  unfold Region.Contains visitReturn
  omega

theorem Located.visitBinding (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b)
    (full : readsImage read b.entry (fetchImage p))
    (can : ∀ v n, inside (b.code p) v n → exec v n)
    (stack : inside (b.scratch p) ((z.args b calls prior x xs).stackBase p)
      (StreamTell.Registered.writable p+p.stack))
    (output : inside (b.scratch p) (scratchAt p b 40) 8) :
    StreamTell.Registered.callerBinding (calls (visitSite p)) (z.args b calls prior x xs) read exec := by
  obtain ⟨_,entry,site,matchBytes⟩ := visitWindow p
  obtain ⟨hit,readBack⟩ := loc.span resolved base g full matchBytes
  refine ⟨(resolved _).1.trans entry,_,List.getElem_mem (n := 0) (by cases p <;> decide),
    (resolved _).2.1.trans site,?_,subvalid g.code hit,?_,?_,?_,?_,can _ _ hit,readBack⟩
  · rw [loc.call resolved base]
    have fit := callGeometry p (visitSite p)
    have addr : (b.entry+BitVec.ofNat 64 (callOffset (visitSite p))).toNat =
        b.entry.toNat + callOffset (visitSite p) := offset_nat g.code fit.2 (by omega)
    rw [addr]
    have step := matchBytes.2.1
    omega
  · exact fun v h u => (g.codeProtected (submem hit u)).1 h
  · exact fun v h u => (g.codeProtected (submem hit u)).2.1 h
  · exact fun v h u => (g.codeProtected (submem hit u)).2.2 (submem stack h)
  · exact fun v h u => (g.codeProtected (submem hit u)).2.2 (submem output h)

end Quic.ConnTell.Registered
