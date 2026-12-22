import Expected.QuicOnAckSampleLink
import Proofs.QuicOnAckSampleArgs
import Proofs.QuicOnAckSpaceLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid submem readsImage)
open Quic.RTTSample (Apart AlignedExtent connectionSize)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem Geometry.sampleLatest (g : Geometry p b) : AlignedExtent (latestPtr p b) 8 :=
  ⟨g.cellAlign (d := latestSlot p) (by cases p <;> decide) (by cases p <;> decide),
   subvalid g.scratch (g.frameWord (off := latestSlot p) (by cases p <;> decide) (by decide))⟩

theorem Geometry.sampleDelay (g : Geometry p b) : AlignedExtent (delayPtr p b) 8 :=
  ⟨g.cellAlign (d := latestSlot p+8) (by cases p <;> decide) (by cases p <;> decide),
   subvalid g.scratch (g.frameWord (off := latestSlot p+8) (by cases p <;> decide) (by decide))⟩

theorem Geometry.sampleApart (g : Geometry p b) {a : Address} {n : Nat}
    (valid : (Region.mk a n).Valid) (away : ∀ v, (Region.mk a n).Contains v → ¬ b.state.Contains v) :
    Apart b.connection connectionSize a n := by
  intro i hi j hj eq
  have left := offset_in g.state g.connRegion hi
  rw [eq] at left
  exact away _ (offset_in valid (show inside ⟨a,n⟩ a n from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj) left

theorem Geometry.sampleStack (g : Geometry p b) {v : Address} (hit : inside (b.scratch p) v 8) :
    Apart b.connection connectionSize v 8 := by
  apply g.sampleApart (subvalid g.scratch hit)
  intro x hx hs
  exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) x hs
    (submem (Geometry.scratchStack p b) (submem hit hx))

def sampleBlock (p : Profile) :=
  let site := RTTSample.Registered.incoming p
  site.call ++ site.continuation

theorem sampleSlice (p : Profile) :
    Call.sample.offset p + (sampleBlock p).length ≤ (fetchImage p).length ∧
    0 < (sampleBlock p).length ∧
    ((fetchImage p).drop (Call.sample.offset p)).take (sampleBlock p).length = sampleBlock p := by
  cases p <;> decide +kernel

theorem sampleLinked (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} (text : readsImage read b.entry (fetchImage p)) :
    RTTSample.Registered.LinkedCall p (calls (Call.sample.index p)) read b.connection := by
  let load := calls (Call.sample.index p)
  obtain ⟨entry,site,_⟩ := bound (Call.sample.index p)
  have span := inside_offset g.code (sampleSlice p).1 (sampleSlice p).2.1
  have dist : load.linkedCall =
      load.linkedEntry - BitVec.ofNat 64 (RTTSample.Registered.incoming p).distance := by
    unfold load
    rw [entry,site]
    cases p <;> rfl
  have disp := load.linkedTarget
  rw [dist] at disp
  refine ⟨dist,?_,?_⟩
  · change load.displacement = _
    bv_omega
  dsimp only
  rw [Call.sample.atCall base placed bound]
  exact ⟨subvalid g.code span,g.sampleApart (subvalid g.code span)
    (fun _ src => (g.codeProtected (submem span src)).1),
    text.part (sampleSlice p).1 (sampleSlice p).2.2⟩

end Quic.OnAck.Registered
