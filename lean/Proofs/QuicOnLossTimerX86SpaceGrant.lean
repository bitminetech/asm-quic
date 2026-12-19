import Proofs.QuicOnLossTimerX86SpaceSite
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

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

theorem SpaceStart.grant (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    Nonempty (Space.X86_64.Entry (spaceOS os) (spaceLoad (a.calls k.index)) s) := by
  have g := e.geometry
  have pc := e.bound.lookup k
  have ret := e.bound.returning k
  have bytes : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.callArea
  have aligned := g.child_aligned
  have away := g.pn_child
  rw [bytes] at stack aligned away
  have cell := subvalid g.scratch stack
  refine ⟨⟨a.readable,a.writable,a.executable,h.running,?_,?_,?_,?_,?_,?_,
    ?_,?_,h.clear,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [space_entry,pc,show (spaceOS os).profile = os.profile by cases os <;> rfl]
    exact h.child e z
  · rw [space_entry,pc];exact h.pc
  · rw [Space.X86_64.input,h.arg,h.index];exact h.valid
  · rw [space_link,ret];exact h.link
  · rw [h.link];exact (e.executable _ (g.resumeInside k.index)).2
  · rw [h.arg];exact g.pnInput.aligned
  · rw [h.out];exact g.pnOutput.aligned
  · rw [h.sp];exact aligned
  · rw [h.arg];exact g.pnInput.fit
  · rw [h.out];exact g.pnOutput.fit
  · rw [h.sp];exact cell
  · rw [space_entry,pc];exact z.valid
  · rw [h.arg]
    exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stack g.pnInput.read hi)))).1
  · rw [h.out]
    exact fun _ hi => (e.writable _ (.inr (offset_in g.scratch g.pnOutput.write hi))).1
  · rw [h.sp]
    exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stack (Geometry.inStack stack) hi)))).1
  · rw [space_entry,pc]
    exact fun _ hi => (z.executable _ (region_hit z.valid hi)).1
  · rw [h.out,h.arg];exact g.pn_distinct
  · rw [h.sp,h.out]
    intro i j hi hj same
    have here := region_hit (r := ⟨a.b.childSP os.profile,8⟩) cell hi
    rw [same] at here
    exact away _ (region_hit (r := ⟨a.b.pnOutput os.profile,8⟩) g.pnOutput.fit hj) here
  · rw [space_entry,pc,h.out];exact g.output_apart z.valid z.stack
  · rw [h.out]
    have link := h.linked e
    cases os <;> exact link

theorem SpaceStart.total (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    ∃ es t, SpaceRun (a.calls k.index) s es t := by
  have entry := h.grant e z
  obtain ⟨t,run⟩ := (space_equal os).terminationAndBounds.1 (spaceLoad (a.calls k.index)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.OnLossTimer.X86_64
