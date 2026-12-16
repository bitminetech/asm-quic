import Proofs.QuicRefAckedChildSpace
import Proofs.QuicStreamAckedView

namespace Quic.RefAcked.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {v : Address}

theorem Geometry.lift_write (g : Geometry pr p)
    (w : StreamAcked.Registered.mutable pr (streamBuffers d p) v) : mutable pr p v := by
  rcases w with data|st
  · exact .inl data
  · exact .inr (g.child_write (d := d) (v := v) (n := 1) st)

theorem Geometry.slot_clear (g : Geometry pr p) (d : Children l) {i j : Nat}
    (fit : inside (p.stackRead pr) (p.frameBase pr + BitVec.ofNat 64 i) 8)
    (bound : i+8 ≤ ownSize pr + pr.stack) (lt : j < 8) :
    ¬ StreamAcked.Registered.mutable pr (streamBuffers d p)
      (p.frameBase pr + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
  rintro (data|st)
  · exact g.stateApart _ data (offset_in g.stackValid fit lt)
  · have top := g.child_top d
    have hi := (StreamAcked.Registered.stack_in st).2
    rw [top,BitVec.add_assoc,← BitVec.ofNat_add] at hi
    have ok : (Region.mk (p.frameBase pr) (ownSize pr + pr.stack)).Valid := by
      change (p.frameBase pr).toNat + (ownSize pr + pr.stack) ≤ 2^64
      rw [g.frame_nat]
      have h := g.stack_hi
      have r := g.space
      unfold totalSize at r
      omega
    have pos : (p.frameBase pr + BitVec.ofNat 64 (i+j)).toNat =
        (p.frameBase pr).toNat + (i+j) :=
      offset_nat ok (by change i+j+1 ≤ ownSize pr + pr.stack; omega) (by decide : 0 < 1)
    omega

end Quic.RefAcked.Registered
