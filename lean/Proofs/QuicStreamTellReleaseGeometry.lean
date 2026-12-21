import Expected.QuicStreamTellRelease
import Proofs.QuicStreamTellHeapWindow
import Proofs.QuicStreamTellCreditGeometry

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid subinside stackWritable)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p} {deps : Dependencies p}

theorem releaseWindow (p : Profile) :
    let i := releaseSite p
    let s := (StreamFree.Registered.linkMap p).incoming[1]'(by cases p <;> decide)
    (callSite i).entry = (StreamFree.Registered.linkMap p).entry ∧
    (callSite i).edge.site = s.site ∧
    matchesSpan i s.setup.length (s.setup ++ s.call ++ s.resume) := by
  cases p <;> unfold matchesSpan <;> decide +kernel

theorem releaseTarget (placed : Located l calls b) :
    (calls (releaseSite p)).actualEntry = b.child .release :=
  (Call.release.target placed).symm

theorem releaseResume (g : Geometry p b) (entry : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (links : Resolved l calls) :
    (b.code p).Contains (continuation (calls (releaseSite p))) := by
  rw [show releaseSite p = Call.release.index p from rfl,Call.release.afterCall entry placed links]
  exact g.site (Call.release.coordinate p).2.2.2

theorem sharedFits (p : Profile) : sharedOffset p + 8 ≤ frame p := by cases p <;> decide

theorem Geometry.offsetCell (g : Geometry p b) :
    inside (b.scratch p) (cell p b (sharedOffset p)) 8 := g.frameWord (sharedFits p) (by decide)

theorem releaseBase (p : Profile) (b : Buffers) (calls : Calls p) (deps : Dependencies p) :
    (releaseArgs p b calls deps).stackBase p = b.stackBase p := by
  change b.fp p - BitVec.ofNat 64 p.stack - BitVec.ofNat 64 (stackWritable p) = _
  unfold Buffers.fp Buffers.stackBase writable depth
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  bv_omega

theorem releaseStack (p : Profile) (b : Buffers) (calls : Calls p) (deps : Dependencies p) :
    inside (b.scratch p) ((releaseArgs p b calls deps).stackBase p) (stackWritable p+p.stack) := by
  rw [releaseBase]
  exact ⟨Nat.le_refl _,Nat.add_le_add_left (by change _ ≤ writable p;unfold writable depth;omega) _⟩

theorem releaseWrite (p : Profile) (b : Buffers) (calls : Calls p) (deps : Dependencies p) :
    inside (b.scratch p) ((releaseArgs p b calls deps).stackBase p) (stackWritable p) := by
  have h := releaseStack p b calls deps
  exact ⟨h.1,Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h.2⟩

theorem Geometry.releaseLow (g : Geometry p b) (calls : Calls p) (deps : Dependencies p) :
    ((releaseArgs p b calls deps).stackBase p).toNat + (stackWritable p + p.stack) ≤
      (b.fp p).toNat := by
  rw [releaseBase,g.child_nat]
  have := g.fp_nat
  have := g.below
  unfold writable depth at *
  omega

theorem Located.releaseLinked {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (loc : Located l calls b) (resolved : Resolved l calls) (base : l.linkedEntry = (linkMap p).entry)
    (g : Geometry p b) (full : readsImage read b.entry (fetchImage p))
    (can : ∀ v n, inside (b.code p) v n → exec v n) :
    StreamFree.Registered.callerBinding (calls (releaseSite p)) (releaseArgs p b calls deps) read exec := by
  obtain ⟨entry,site,matchBytes⟩ := releaseWindow p
  obtain ⟨hit,readBack⟩ := loc.span resolved base g full matchBytes
  refine ⟨(resolved _).1.trans entry,_,List.getElem_mem (n := 1) (by cases p <;> decide),
    (resolved _).2.1.trans site,?_,subvalid g.code hit,?_,?_,can _ _ hit,readBack⟩
  · have fit : callOffset (releaseSite p) + 1 ≤ (fetchImage p).length := by
      cases p <;> decide +kernel
    have eq : (b.entry + BitVec.ofNat 64 (callOffset (releaseSite p))).toNat =
        b.entry.toNat + callOffset (releaseSite p) :=
      Quic.HeapAlloc.Registered.offset_nat g.code fit (by decide)
    rw [loc.call resolved base,eq]
    have := matchBytes.2.1
    omega
  · exact fun x a h => (g.codeProtected (submem hit h)).1 a
  · exact fun x a h => (g.codeProtected (submem hit h)).2.2.2 (submem (releaseStack p b calls deps) a)

end Quic.StreamTell.Registered
