import Proofs.QuicStreamAckedEdges
import Expected.QuicStreamAckedMotion

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {b : Bool}
variable {v : Address} {n : Nat}

namespace Geometry

variable (g : Geometry pr p)
include g

theorem offset_nat_eq :
    (p.offsetPtr pr).toNat = (p.frameBase pr).toNat + localStart pr + 24 := by
  rw [← g.arg_nat]
  have bound := g.arg_area.2
  change (p.arg pr).toNat + 32 ≤ (p.stackWrite pr).base.toNat + totalSize pr at bound
  rw [g.stack_nat] at bound
  have := g.space
  unfold Buffers.offsetPtr
  rw [BitVec.toNat_add,show (24 : Address).toNat = 24 by rfl,Nat.mod_eq_of_lt (by omega)]

theorem offsetInside : inside (p.stackWrite pr) (p.offsetPtr pr) 8 := by
  have h := g.arg_area
  unfold inside at *
  rw [g.offset_nat_eq,← g.arg_nat]
  omega

theorem move_space : 48 + pr.stack ≤ (p.frameBase pr).toNat := by
  have := g.space
  have lim : 48 + pr.stack ≤ StreamLoss.Registered.stackLimit pr := by cases pr <;> decide
  rw [g.frame_nat]
  unfold totalSize at *
  omega

theorem move_base (b : Bool) :
    ((moveLayout p pr b).stackBase pr).toNat + 48 + pr.stack = (p.frameBase pr).toNat := by
  have := g.move_space
  have := g.child_nat
  change (p.childSP pr - 48).toNat + 48 + pr.stack = _
  rw [BitVec.toNat_sub_of_le (by change 48 ≤ (p.childSP pr).toNat;omega)]
  change (p.childSP pr).toNat - 48 + 48 + pr.stack = _
  omega

theorem move_stack (b : Bool) :
    inside (p.stackWrite pr) ((moveLayout p pr b).stackBase pr) (48 + pr.stack) := by
  have := g.move_base b
  have := g.space
  have lim : 48 + pr.stack ≤ StreamLoss.Registered.stackLimit pr := by cases pr <;> decide
  have := g.frame_nat
  unfold inside
  rw [g.stack_nat]
  change _ ∧ _ ≤ _ + totalSize pr
  unfold totalSize at *
  omega

theorem move_read (h : inside ((moveLayout p pr b).stackRead pr) v n) :
    inside (p.stackWrite pr) v n := by
  obtain ⟨lo,hi⟩ := g.move_stack b
  exact ⟨Nat.le_trans lo h.1,Nat.le_trans h.2 hi⟩

theorem move_write (h : inside ((moveLayout p pr b).stackWrite pr) v n) :
    inside (p.stackWrite pr) v n :=
  g.move_read (b := b) ⟨h.1,Nat.le_trans h.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem move_offset (h : inside (moveLayout p pr b).offsetRegion v n) :
    inside (p.stackWrite pr) v n :=
  ⟨Nat.le_trans g.offsetInside.1 h.1,Nat.le_trans h.2 g.offsetInside.2⟩

end Geometry
end Quic.StreamAcked.Registered
