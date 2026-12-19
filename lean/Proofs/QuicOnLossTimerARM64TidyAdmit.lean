import Proofs.QuicOnLossTimerARM64TidyValues
import Expected.QuicOnLossTimerARM64TidyEnv
import Proofs.QuicOnLossTimerLookup
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
open Quic.RingTidy.ARM64 (ExecutionEntry metadata StoreSeparated)
variable {r : Ring} {n : Nat} {m : Bytes}

theorem TidyStart.child (h : TidyStart a r n m s) (z : TidyEnv a) :
    Quic.RingTidy.ARM64.HasImage (a.b.child .tidy) s.mem := by
  apply z.image
  · intro v hv
    apply MemoryFrame.outside h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv
  · exact MemoryFrame.perm h.framed

theorem tidySeparated (e : Loaded load a) (z : TidyEnv a) {v : Address}
    (ok : inside a.b.arena v 8) : StoreSeparated (a.b.child .tidy) v := by
  intro i hi j hj same
  have entry := submem ok (region_hit (subvalid e.geometry.state ok) (i := i) hi)
  rw [same] at entry
  exact z.state _ entry (region_hit z.valid (i := j) hj)

theorem TidyStart.admitEntry (e : Loaded load a) (z : TidyEnv a) (h : TidyStart a r n m s) :
    ExecutionEntry (a.b.child .tidy) s := by
  have g := e.geometry
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  have ptr : RingTidy.ARM64.metadata s = a.b.connection + 2200 := h.metadata
  have lo : inside a.b.arena (RingTidy.ARM64.metadata s + 8) 8 := by
    rw [ptr,BitVec.add_assoc];exact g.connWord (off := 2208) (by decide)
  have hi : inside a.b.arena (RingTidy.ARM64.metadata s + 16) 8 := by
    rw [ptr,BitVec.add_assoc];exact g.connWord (off := 2216) (by decide)
  refine ⟨h.pc,h.running,h.child z,?_,?_,?_,?_,?_,?_,h.framed.write e _ _ (.inl lo),
    h.framed.write e _ _ (.inl hi),tidySeparated e z lo,tidySeparated e z hi⟩
  · rw [h.sp];exact g.fp_aligned
  · intro off hit
    apply h.framed.read e
    apply Or.inr
    apply Or.inl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · rw [ptr,show ∀ x : Address, x+0 = x from fun _ => BitVec.add_zero _]
      exact g.connWord (off := 2200) (by decide)
    · exact lo
    · exact hi
  · intro j hj
    rw [cap] at hj
    rw [h.address]
    exact h.framed.read e _ _ (.inr (.inl (h.shape.address g hj).1))
  · rw [cap];exact h.shape.limit
  · rw [hd,cap];exact h.shape.first
  · rw [num,cap];exact h.shape.bound

end Quic.OnLossTimer.ARM64
