import Proofs.QuicFrameCloseMark
namespace Quic.FrameClose.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (subvalid submem wordAt written)

theorem markedKind {p : Put24.Contract.Profile} {b : Buffers} {m orig : Bytes}
    (g : Geometry p b) (view : View b m (marked b orig)) (a : Agrees b orig) :
    wordAt m (b.request+16) = if b.app then 29 else 28 := by
  have hit : HeapFree.Registered.inside b.input (b.request+16) 8 :=
    inside_offset g.event (d := 16) (by change 16 + 8 ≤ 24; decide) (by decide)
  have fit := subvalid g.event hit
  have read := viewWord g view hit
  have clean : word (marked b orig) (b.request+16) = word orig (b.request+16) := by
    unfold word
    apply congrArg (BitVec.ofNat 64)
    apply Quic.StreamDropRx.readLE_agree
    intro i hi
    have pos := offset_nat fit (d := i) (w := 1) hi (by decide)
    unfold marked written Write.apply
    dsimp only
    rw [if_neg]
    intro overwrite
    exact g.eventApart (by simp) _ (offset_in g.event hit hi)
      (submem (reasonCell g) (by unfold Region.Contains;rw [pos];exact overwrite))
  exact read.trans (clean.trans a.kind)

end Quic.FrameClose.Registered
