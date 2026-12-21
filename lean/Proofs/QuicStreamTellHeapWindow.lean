import Expected.QuicStreamTellHeap
import Proofs.QuicStreamTellHandleWindow
import Proofs.QuicStreamTellActionData
import Proofs.QuicStreamTellBranch
import Proofs.QuicStreamTellGate
import Proofs.QuicStreamTellSite

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem heapWindow (p : Profile) :
    let i := heapSite p
    let s := (HeapFree.Registered.edges p)[14]'(by cases p <;> decide)
    (callSite i).entry = s.linkedEntry ∧ (callSite i).edge.site = s.linkedCall ∧
    matchesSpan i 0 (s.bytes ++ s.continuation) := by
  cases p <;> unfold matchesSpan <;> decide +kernel

theorem heapTarget (placed : Located l calls b) :
    (calls (heapSite p)).actualEntry = b.child .heapFree :=
  (Call.releaseBlock.target placed).symm

theorem heapResume (g : Geometry p b) (entry : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (links : Resolved l calls) :
    (b.code p).Contains (continuation (calls (heapSite p))) := by
  have atPC : continuation (calls (heapSite p)) =
      b.entry + BitVec.ofNat 64 (Call.releaseBlock.next p) :=
    Call.releaseBlock.afterCall entry placed links
  rw [atPC]
  exact g.site (Call.releaseBlock.coordinate p).2.2.2

theorem releaseFits (p : Profile) : releaseSlot p + 8 ≤ frame p := by cases p <;> decide

theorem Geometry.releaseCell (g : Geometry p b) :
    inside (b.scratch p) (cell p b (releaseSlot p)) 8 := g.frameWord (releaseFits p) (by decide)

theorem Located.heapLinked {read : Address → BitVec 8} (loc : Located l calls b)
    (resolved : Resolved l calls) (base : l.linkedEntry = (linkMap p).entry)
    (g : Geometry p b) (full : readsImage read b.entry (fetchImage p)) :
    HeapFree.Registered.Linked (calls (heapSite p)) (heapArgs p b calls) read := by
  obtain ⟨entry,site,matchBytes⟩ := heapWindow p
  obtain ⟨hit,readBack⟩ := loc.span resolved base g full matchBytes
  simp only [BitVec.ofNat_eq_ofNat,BitVec.sub_zero] at hit readBack
  refine ⟨_,List.getElem_mem (l := HeapFree.Registered.edges p) (n := 14) (by cases p <;> decide),
    (resolved _).1.trans entry,(resolved _).2.1.trans site,rfl,subvalid g.code hit,?_,?_,readBack⟩
  · exact fun x a h => (g.codeProtected (submem hit h)).1 a
  · exact fun x a h => (g.codeProtected (submem hit h)).2.2.2 (submem g.releaseCell a)

theorem HeapSpan.leases (z : HeapSpan p b) (g : Geometry p b)
    (entry : l.linkedEntry = (linkMap p).entry) (loc : Located l calls b)
    (links : Resolved l calls) :
    HeapFree.Registered.Leases (heapArgs p b calls) (StreamFree.Registered.heapText p) p.stack := by
  have cellValid := subvalid g.scratch g.releaseCell
  have stackValid := subvalid g.stack g.childStack
  have stackSub : inside (b.scratch p) (childSP p b) p.stack := by
    have lo := g.below
    have eq := g.fp_nat
    have top := g.stack_nat
    unfold inside childSP
    rw [g.nested_sp]
    simp only [Buffers.scratch,writable,depth] at *
    omega
  refine ⟨?_,?_,?_,?_,z.apart _ (heapResume g entry loc links)⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact g.state
    · exact cellValid
    · exact z.valid
    · exact stackValid
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact g.aligned _ (by simp [heapArgs])
    · exact g.cellAligned (releaseFits p) (by cases p <;> decide)
  · intro r hr v ha hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact (List.pairwise_cons.mp g.apart).1 _ (by simp) v ha
        (submem (Geometry.scratchStack p b) (submem g.releaseCell hb))
    · exact (z.protectedData _ hb).1 ha
    · exact (List.pairwise_cons.mp g.apart).1 _ (by simp) v ha (submem g.childStack hb)
  · intro r hr v ha hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact (z.protectedData _ hb).2.2.2 (submem g.releaseCell ha)
    · change (Region.mk (cell p b (releaseSlot p)) 8).Contains v at ha
      change (Region.mk (childSP p b) p.stack).Contains v at hb
      have := g.below
      have := g.fp_nat
      simp only [Region.Contains,g.cellNat (releaseFits p),childSP,g.nested_sp] at ha hb
      unfold writable depth at *
      omega

end Quic.StreamTell.Registered
