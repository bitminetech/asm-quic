import Proofs.QuicFrameAckARM64SpaceCode

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots temps : Slots} {k : SpaceID}

theorem AtSpace.entry (h : AtSpace a m slots temps k s) (e : Loaded l a) (z : SpaceImage a) :
    Space.ARM64.Entry (spaceOS os)
      (spaceLoad (a.calls (k.call.index os.profile))) s := by
  have g := e.geometry
  have inp := g.spaceInHit
  have out := g.spaceOutHit
  have src := subinside (Geometry.scratchStack _ _) inp
  have rd : reads os.profile a.b (spaceIn os.profile a.b) 8 := .inr (.inr (.inr (.inr src)))
  have al : os.profile.stack = 0 := by cases os <;> rfl
  have align := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at align
  have valid : Space.Registered.validIndex k.value := by
    unfold Space.Registered.validIndex
    cases k <;> decide
  refine ⟨h.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.site e⟩
  · rw [space_entry,spaceTarget k e]
    exact h.child z
  · rw [space_entry,spaceTarget k e]
    exact h.pcEq
  · rw [h.index e];exact valid
  · rw [space_link,← resume_eq e];exact h.link
  · rw [h.arg]
    exact g.cellAlign (d := spaceInOffset os.profile) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.out]
    exact g.cellAlign (d := spaceInOffset os.profile+8) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.sp];exact align.trans al
  · rw [h.arg];exact subvalid g.scratch inp
  · rw [h.out];exact subvalid g.scratch out
  · rw [space_entry,spaceTarget k e];exact z.valid
  · rw [h.arg];exact h.frame.read e _ _ rd
  · rw [h.out];exact h.frame.write e _ _ (.inr (.inr (.inr out)))
  · rw [h.out,h.arg];exact g.spaceSeparate
  · rw [space_entry,spaceTarget k e,h.out]
    intro i j hi hj eq
    have hit := offset_in z.valid
      (show inside (spaceText a.b) (a.b.child .space) 28 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    rw [eq] at hit
    exact (z.fixed _ hit) _ (by simp) (offset_in g.scratch out hj)

end Quic.FrameAck.ARM64
