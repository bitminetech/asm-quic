import Proofs.QuicDetectLossNested
import Proofs.QuicDetectLossView

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)

variable {pr : Profile} {l : Load pr} {b len : Nat} {p : Buffers} {v : Address}

def nestedMutable (pr : Profile) (p : Buffers) (b : Nat) (v : Address) :=
  p.ram.Contains v ∨ (childWrite p pr b).Contains v

theorem Loan.lift_write (loan : Loan pr p b len)
    (w : nestedMutable pr p b v) : mutable pr p v := by
  rcases w with data|st
  · exact .inl data
  · exact .inr (loan.stack_mem ⟨st.1,Nat.lt_of_lt_of_le st.2
      (Nat.add_le_add_left (Nat.le_add_right _ pr.stack) _)⟩)

theorem Geometry.slot_clear (g : Geometry pr p) (loan : Loan pr p b len) {i j : Nat}
    (fit : inside (p.stackRead pr) (p.frameBase pr + BitVec.ofNat 64 i) 8)
    (bound : i+8 ≤ ownSize pr + pr.stack) (lt : j < 8) :
    ¬ nestedMutable pr p b
      (p.frameBase pr + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
  rintro (data|st)
  · exact g.stateApart _ data (offset_in g.stackValid fit lt)
  · have top := loan.top
    have hi : (p.frameBase pr + BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat <
        (childStack p pr b).base.toNat + (b + pr.stack) :=
      Nat.lt_of_lt_of_le st.2 (Nat.add_le_add_left (Nat.le_add_right _ pr.stack) _)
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

end Quic.DetectLoss.Registered
