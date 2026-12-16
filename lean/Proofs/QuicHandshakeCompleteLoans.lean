import Proofs.QuicHandshakeCompleteGeometry
import Expected.QuicHandshakeCompleteSites

namespace Quic.HandshakeComplete.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)
variable {p : Buffers} {pr : Profile}

theorem Geometry.child_nat (g : Geometry pr p) :
    (p.childSP pr).toNat + pr.stack = (p.frameBase pr).toNat := by
  have cap : pr.stack ≤ 256 := by cases pr <;> decide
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
  have cap : pr.stack ≤ 256 := by cases pr <;> decide
  have n := g.space
  have eq := g.frame_nat
  have base := g.child_nat
  have step : pr.stack < 2^64 := by cases pr <;> decide
  unfold inside
  rw [g.stack_nat]
  change _ ∧ _ ≤ _ + totalSize pr
  unfold totalSize at *
  omega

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

theorem Geometry.arg_valid (g : Geometry pr p) : (Region.mk (p.arg pr) 8).Valid := by
  have fit := g.local_word.2
  have v := g.stackValid
  change (p.stackWrite pr).base.toNat + (totalSize pr + pr.stack) ≤ 2^64 at v
  change (p.arg pr).toNat + 8 ≤ (p.stackWrite pr).base.toNat + totalSize pr at fit
  change (p.arg pr).toNat + 8 ≤ 2^64
  omega

end Quic.HandshakeComplete.Registered
