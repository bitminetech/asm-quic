import Proofs.QuicOnLossTimerX86TidyValues
import Expected.QuicOnLossTimerX86TidyEnv
import Proofs.QuicOnLossTimerLookup
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
open Quic.RingTidy.X86_64 (ExecutionEntry OutsideStores)
variable {r : Ring} {n : Nat} {m : Bytes}

theorem TidyStart.child (h : TidyStart a r n m s) (z : TidyEnv a) :
    Quic.RingTidy.X86_64.memoryImage (a.b.child .tidy) s.mem = RingTidy.X86_64.byteImage := by
  apply z.image
  · intro v hv
    apply h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv

theorem TidyStart.outside (e : Loaded load a) (h : TidyStart a r n m s)
    {v : Address} (out : ¬ a.b.arena.Contains v) : OutsideStores s v := by
  intro i hi
  rw [h.metadata,BitVec.add_assoc (a.b.connection) 2200 8,BitVec.add_assoc (a.b.connection) 2200 16]
  have no (d : Nat) (fit : d+8 ≤ 2520) :
      v ≠ a.b.connection + BitVec.ofNat 64 d + BitVec.ofNat 64 i := by
    intro eq
    apply out
    rw [eq]
    have ok := e.geometry.connWord fit
    exact submem ok (region_hit (subvalid e.geometry.state ok) (i := i) hi)
  exact ⟨no 2208 (by decide),no 2216 (by decide)⟩

theorem TidyStart.admitEntry (e : Loaded load a) (z : TidyEnv a) (h : TidyStart a r n m s) :
    ExecutionEntry (a.b.child .tidy) s := by
  have g := e.geometry
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  refine ⟨h.pc,h.running,h.child z,?_,(z.executable _ (region_hit z.valid (i := 11) (by change 11 < 66;decide))).2,
    (z.executable _ (region_hit z.valid (i := 55) (by change 55 < 66;decide))).2,?_,?_,?_,?_,?_,?_⟩
  · rw [h.sp,g.child_aligned];cases os <;> rfl
  · rw [cap];exact h.shape.limit
  · rw [hd,cap];exact h.shape.first
  · rw [num,cap];exact h.shape.bound
  · intro i hi
    exact h.outside e (fun hit => z.state _ hit (region_hit z.valid (i := i) hi))
  · intro i hi
    rw [h.sp]
    apply h.outside e
    intro hit
    have ar : inside (a.b.scratch os.profile) (a.b.childSP os.profile) 8 := by
      have ar := g.callArea
      rw [show os.profile.stack = 8 by cases os <;> rfl] at ar
      exact ar
    have st := submem ar (region_hit (subvalid g.scratch ar) (i := i) hi)
    exact g.stateApart (r := a.b.stack os.profile) (by simp) _ hit (submem (Geometry.scratchStack _ _) st)
  · rw [h.link,resume2];exact canonicalSite e 139 (by decide)

end Quic.OnLossTimer.X86_64
