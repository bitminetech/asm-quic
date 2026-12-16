import Proofs.QuicStreamAckedMoveImages

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {b : Bool}
variable {v : Address} {n : Nat}

def borrowed (pr : Profile) (p : Buffers) (v : Address) :=
  p.ram.Contains v ∨ (p.stackWrite pr).Contains v ∧ v.toNat < (p.frameBase pr).toNat

theorem borrowed_in (pr : Profile) (p : Buffers) (v : Address) (h : borrowed pr p v) :
    mutable pr p v := h.imp id And.left

theorem Geometry.childWrite (g : Geometry pr p)
    (hit : ((moveLayout p pr b).stackWrite pr).Contains v) : borrowed pr p v := by
  have base := g.move_base b
  refine .inr ⟨g.local_in (b := b) hit,?_⟩
  change _ ∧ v.toNat < ((moveLayout p pr b).stackBase pr).toNat + 48 at hit
  omega

theorem Geometry.keep_local (g : Geometry pr p) {i j : Nat}
    (fit : i + 8 ≤ ownSize pr + pr.stack) (lt : j < 8) :
    ¬ borrowed pr p (p.frameBase pr + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
  have base := g.frame_nat
  have hi := g.stack_hi
  have space := g.space
  have n : ownSize pr ≤ p.sp.toNat := Nat.le_trans (Nat.le_add_right _ _) space
  have eq : (p.frameBase pr + BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat =
      (p.frameBase pr).toNat+i+j := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rintro (state|stk)
  · apply g.stateApart _ state
    change (p.stackWrite pr).base.toNat ≤ _ ∧
      _ < (p.stackWrite pr).base.toNat + (totalSize pr+pr.stack)
    rw [g.stack_nat,eq]
    unfold totalSize at *
    omega
  · have := stk.2
    omega

end Quic.StreamAcked.Registered
