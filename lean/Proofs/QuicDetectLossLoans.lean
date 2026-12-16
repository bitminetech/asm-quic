import Proofs.QuicDetectLossGeometry
import Expected.QuicDetectLossSites

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)
variable {p : Buffers} {pr : Profile}

theorem Geometry.arg_nat (g : Geometry pr p) :
    (p.arg pr).toNat = (p.frameBase pr).toNat + localStart pr :=
  offset_nat g.frame_valid (by change localStart pr + 32 ≤ ownSize pr; cases pr <;> decide)
    (by decide : 0 < 32)

theorem Geometry.child_nat (g : Geometry pr p) :
    (p.childSP pr).toNat + pr.stack = (p.frameBase pr).toNat := by
  have cap : pr.stack ≤ pr.stack + RecordGone.Registered.totalSize pr := by cases pr <;> decide
  have n := g.space
  have eq := g.frame_nat
  unfold Buffers.childSP
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  have step : pr.stack < 2^64 := by cases pr <;> decide
  have hi := (p.frameBase pr).isLt
  unfold totalSize at n
  omega

theorem Geometry.child_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.childSP pr) pr.stack := by
  have cap : pr.stack ≤ pr.stack + RecordGone.Registered.totalSize pr := by cases pr <;> decide
  have n := g.space
  have eq := g.frame_nat
  have base := g.child_nat
  have step : pr.stack < 2^64 := by cases pr <;> decide
  unfold inside
  rw [g.stack_nat]
  change _ ∧ _ ≤ _ + totalSize pr
  unfold totalSize at *
  omega

theorem Geometry.arg_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.arg pr) 32 :=
  g.in_frame (by cases pr <;> decide) (by decide)

theorem Geometry.child_align (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) :
    (p.childSP pr).toNat % 16 = pr.stack := by
  have hi := g.frame_align align
  have base := g.child_nat
  have step : pr.stack = 0 ∨ pr.stack = 8 := by cases pr <;> decide
  omega

theorem Geometry.arg_align (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) :
    (p.arg pr).toNat % 8 = 0 := by
  have hi := g.frame_align align
  rw [g.arg_nat]
  have step : localStart pr % 8 = 0 := by cases pr <;> decide
  omega

theorem Geometry.arg_word (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.arg pr) 8 :=
  ⟨g.arg_area.1,Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 32) _) g.arg_area.2⟩

theorem Geometry.arg_valid (g : Geometry pr p) : (Region.mk (p.arg pr) 8).Valid := by
  have fit := g.arg_word.2
  have v := g.stackValid
  change (p.stackWrite pr).base.toNat + (totalSize pr + pr.stack) ≤ 2^64 at v
  change (p.arg pr).toNat + 8 ≤ (p.stackWrite pr).base.toNat + totalSize pr at fit
  change (p.arg pr).toNat + 8 ≤ 2^64
  omega

theorem Geometry.output_nat (g : Geometry pr p) :
    (p.output pr).toNat = (p.arg pr).toNat + 8 := by
  have bound := g.arg_area.2
  have lim := g.stackValid
  change (p.stackWrite pr).base.toNat + (totalSize pr + pr.stack) ≤ 2^64 at lim
  change (p.arg pr).toNat + 32 ≤ (p.stackWrite pr).base.toNat + totalSize pr at bound
  rw [Buffers.output,BitVec.toNat_add]
  change (_ + 8) % 2^64 = _
  omega

theorem Geometry.output_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.output pr) 8 := by
  obtain ⟨x,y⟩ := g.arg_area
  unfold inside
  rw [g.output_nat]
  omega

theorem Geometry.output_valid (g : Geometry pr p) : (Region.mk (p.output pr) 8).Valid := by
  have fit := g.output_area.2
  have v := g.stackValid
  change (p.stackWrite pr).base.toNat + (totalSize pr + pr.stack) ≤ 2^64 at v
  change (p.output pr).toNat + 8 ≤ (p.stackWrite pr).base.toNat + totalSize pr at fit
  change (p.output pr).toNat + 8 ≤ 2^64
  omega

theorem Geometry.output_align (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) :
    (p.output pr).toNat % 8 = 0 := by
  rw [g.output_nat]
  have := g.arg_align align
  omega

theorem Geometry.distinct (g : Geometry pr p) :
    (Region.mk (p.output pr) 8).Disjoint (Region.mk (p.arg pr) 8) := by
  intro x h k
  change (p.output pr).toNat ≤ x.toNat ∧ _ at h
  change _ ∧ x.toNat < (p.arg pr).toNat + 8 at k
  have := g.output_nat
  omega

end Quic.DetectLoss.Registered
