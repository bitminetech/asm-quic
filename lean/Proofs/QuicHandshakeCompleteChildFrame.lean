import Proofs.QuicDiscardSpaceView
import Proofs.QuicHandshakeCompleteDiscardLink

namespace Quic.HandshakeComplete.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
variable {p : Buffers} {pr : Profile} {l : Load pr} {v : Address}

/-- The callee may use stack storage below the wrapper, never the wrapper's
    locals, nonvolatile register spills or incoming return address. -/
def childWrite (pr : Profile) (p : Buffers) (v : Address) :=
  p.ram.Contains v ∨ (p.stackWrite pr).Contains v ∧ v.toNat < (p.frameBase pr).toNat

theorem child_mutable (h : childWrite pr p v) : mutable pr p v :=
  h.imp_right And.left

theorem discard_child (g : Geometry pr p) (d : Children l)
    (hit : DiscardSpace.Registered.mutable pr (discardBuffers p d) v) : childWrite pr p v :=
  hit.imp_right fun st => (g.borrow d).write_in st

theorem child_protect (g : Geometry pr p) {i j : Nat} (lo : i + 8 ≤ ownSize pr + pr.stack)
    (fit : inside (p.stackRead pr) (p.frameBase pr + BitVec.ofNat 64 i) 8) (hj : j < 8) :
    ¬ childWrite pr p (p.frameBase pr + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
  rintro (st|below)
  · exact g.stateApart _ st (offset_in g.stackValid fit hj)
  · have ok : (Region.mk (p.frameBase pr) (ownSize pr + pr.stack)).Valid := by
      change (p.frameBase pr).toNat + (ownSize pr + pr.stack) ≤ 2^64
      have room := g.space
      have hi := g.stack_hi
      unfold totalSize at room
      rw [g.frame_nat];omega
    have outside := below.2
    rw [BitVec.add_assoc,← BitVec.ofNat_add,offset_nat ok
      (show i+j+1 ≤ ownSize pr + pr.stack by omega) (by decide : 0 < 1)] at outside
    change (p.frameBase pr).toNat + (i+j) < (p.frameBase pr).toNat at outside
    omega

end Quic.HandshakeComplete.Registered
