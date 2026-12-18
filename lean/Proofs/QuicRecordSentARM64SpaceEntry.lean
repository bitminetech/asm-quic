import Proofs.QuicRecordSentARM64EnterSpace

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in)
open Quic.Space.Registered (LinkedCall)


theorem spaceWord (e : Loaded load a) (h : SpaceReady a s) :
    Quic.Space.ARM64.input s = BitVec.ofNat 64 a.x.space := by
  have input := e.geometry.requestWord (d := 16) (by decide) (by decide)
  have fit : (a.b.request + 16).toNat + 8 ≤ 2^64 := subvalid e.geometry.event input.hit
  change s.mem.read64 (reg s 0) = _
  rw [h.input, read_word _ _ fit,spaceRead e h]

theorem spaceBase (e : Loaded load a) :
    (spaceLoad os a.calls.space).actualEntry = a.b.space := by
  cases os <;> exact e.located.space.symm

theorem spaceReturn (e : Loaded load a) :
    (spaceLoad os a.calls.space).actualCall + 4 = a.b.entry + 192 := by
  have eq : (spaceLoad os a.calls.space).actualCall = a.calls.space.actualCall := by cases os <;> rfl
  rw [eq,spaceCall e.located e.link e.incoming.1,BitVec.add_assoc]
  cases os <;> rfl

theorem spaceEntry (e : Loaded load a) (h : SpaceReady a s) :
    Quic.Space.ARM64.Entry (spaceOS os) (spaceLoad os a.calls.space) s := by
  have g := e.geometry
  have f := h.held.frame
  have code := Framed.text e f
  have window := g.spaceWindow (w := 28) (by decide)
  have input := g.requestWord (d := 16) (by decide) (by decide)
  have hit := spaceInside e.located e.link e.incoming.1 g
  have member : a.b.code os.profile ∈ a.b.images os.profile := by simp [Buffers.images]
  have ix := validSpace e.input.valid
  rw [← spaceWord e h] at ix

  have src : Quic.Space.ARM64.inputPtr s = a.b.request + 16 := h.input
  have out : Quic.Space.ARM64.outputPtr s = a.b.locator os.profile := h.output
  have exec : s.mem.canExec a.calls.space.actualCall (spaceBytes os.profile).length = true :=
    (MemoryFrame.executable f _ _).trans (e.executable _ member _ _ hit)
  have edge := spaceLinked e.located e.link e.incoming.1 g code.linked
    (exec := fun v n => s.mem.canExec v n = true) exec
  refine ⟨h.held.live,?_,h.pc.trans (spaceBase e).symm,ix,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [spaceBase e]; exact code.space
  · rw [spaceReturn e]; exact h.link
  · rw [src]; exact input.aligned
  · rw [out]; exact g.locator.2.2
  · rw [h.held.sp,frame_eq _ os]; exact g.fp_aligned
  · rw [src]; exact subvalid g.event input.hit
  · rw [out]; exact g.resultValid
  · rw [spaceBase e]; exact window.1
  · rw [src]; exact Framed.read e f _ _ (.inl input.hit)
  · rw [out]; exact Framed.write e f _ _ (.inr g.locator.1)
  · rw [src,out]; exact g.locatorRequest
  · rw [spaceBase e,out]
    exact fun _ _ hi hj => Ne.symm (apartBytes g.resultValid window.1 window.2 hj hi)
  · rw [out]; cases os <;> exact edge

end Quic.RecordSent.ARM64
