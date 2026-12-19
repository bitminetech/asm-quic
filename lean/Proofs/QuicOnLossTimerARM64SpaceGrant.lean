import Proofs.QuicOnLossTimerARM64SpaceSite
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

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

theorem SpaceStart.grant (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    Space.ARM64.Entry (spaceOS os) (spaceLoad (a.calls k.index)) s := by
  have g := e.geometry
  have pc := e.bound.lookup k
  have ret := e.bound.returning k
  refine ⟨h.running,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [space_entry,pc];exact h.child e z
  · rw [space_entry,pc];exact h.pc
  · rw [Space.ARM64.input,h.arg,h.index];exact h.valid
  · rw [space_link,ret];exact h.link
  · rw [h.arg];exact g.pnInput.aligned
  · rw [h.out];exact g.pnOutput.aligned
  · rw [h.sp];exact g.fp_aligned
  · rw [h.arg];exact g.pnInput.fit
  · rw [h.out];exact g.pnOutput.fit
  · rw [space_entry,pc];exact z.valid
  · rw [h.arg];exact h.framed.read e _ _ (.inr (.inr g.pnInput.read))
  · rw [h.out];exact h.framed.write e _ _ (.inr g.pnOutput.write)
  · rw [h.out,h.arg];exact g.pn_distinct
  · rw [space_entry,pc,h.out];exact g.output_apart z.valid z.stack
  · rw [h.out]
    have link := h.linked e
    cases os <;> exact link

theorem SpaceStart.total (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    ∃ es t, SpaceRun (a.calls k.index) s es t := by
  have entry := h.grant e z
  obtain ⟨t,run⟩ := (space_equal os).terminationAndBounds.1 (spaceLoad (a.calls k.index)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.OnLossTimer.ARM64
