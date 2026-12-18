import Proofs.QuicFrameCloseDecoderResult

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (wordAt written Spill subvalid submem)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {v : Address}

def marked (b : Buffers) (m : Bytes) := written m (b.state + 88) 2

theorem reasonCell (g : Geometry p b) : inside b.arena (b.state + 88) 8 :=
  inside_offset g.state (d := 88) (by change 88 + 8 ≤ 2520; decide) (by decide)

theorem markView (h : View b m orig) : View b (marked b m) (marked b orig) := by
  intro x hx
  unfold marked written Write.apply
  dsimp only
  rw [h x hx]

theorem markStack (g : Geometry p b) (hit : inside (b.stack p) v 8) :
    wordAt (marked b m) v = wordAt m v := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos := offset_nat (subvalid g.stack hit) (d := i) (w := 1) hi (by decide)
  unfold marked written Write.apply
  dsimp only
  rw [if_neg]
  intro overwrite
  exact g.stateApart (by simp) _ (submem (reasonCell g) (by
    unfold Region.Contains
    rw [pos]
    exact overwrite)) (offset_in g.stack hit hi)

theorem reasonAligned (g : Geometry p b) : (b.state + 88).toNat % 8 = 0 := by
  have off := offset_nat g.state (d := 88) (w := 8) (by change 88+8 ≤ 2520; decide) (by decide)
  simp only [Buffers.arena] at off
  change (b.state + BitVec.ofNat 64 88).toNat % 8 = 0
  rw [off]
  have := g.stateAlign
  omega

end Quic.FrameClose.Registered
