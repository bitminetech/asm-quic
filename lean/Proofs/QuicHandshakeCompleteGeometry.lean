import Expected.QuicHandshakeCompleteLayout
import Proofs.QuicHeapAllocRegion

namespace Quic.HandshakeComplete.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {p : Buffers} {pr : Profile} {a : Address} {n : Nat}

theorem Geometry.frame_nat (g : Geometry pr p) :
    (p.frameBase pr).toNat = p.sp.toNat - ownSize pr := by
  have ge := g.space
  have n : ownSize pr ≤ p.sp.toNat := Nat.le_trans (Nat.le_add_right _ _) ge
  have h : (BitVec.ofNat 64 (ownSize pr)).toNat = ownSize pr := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt n p.sp.isLt)]
  unfold Buffers.frameBase
  rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 (ownSize pr)).toNat ≤ p.sp.toNat by rwa [h]),h]

theorem Geometry.stack_nat (g : Geometry pr p) :
    (p.stackWrite pr).base.toNat = p.sp.toNat - totalSize pr := by
  have n := g.space
  have h : (BitVec.ofNat 64 (totalSize pr)).toNat = totalSize pr := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt n p.sp.isLt)]
  change (p.sp - BitVec.ofNat 64 (totalSize pr)).toNat = _
  rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 (totalSize pr)).toNat ≤ p.sp.toNat by rwa [h]),h]

theorem Geometry.stack_hi (g : Geometry pr p) : p.sp.toNat + pr.stack ≤ 2^64 := by
  have ge := g.space
  have fit := g.stackValid
  change (p.stackWrite pr).base.toNat + (totalSize pr + pr.stack) ≤ 2^64 at fit
  rw [g.stack_nat] at fit
  omega

theorem Geometry.frame_valid (g : Geometry pr p) : (p.frame pr).Valid := by
  change (p.frameBase pr).toNat + ownSize pr ≤ 2^64
  rw [g.frame_nat]
  have hi := p.sp.isLt
  have lo := g.space
  unfold totalSize at lo
  omega

theorem Geometry.stack_read (_g : Geometry pr p) (inWrite : inside (p.stackWrite pr) a n) :
    inside (p.stackRead pr) a n :=
  ⟨inWrite.1,Nat.le_trans inWrite.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem Geometry.in_frame (g : Geometry pr p) {off : Nat}
    (fit : off + n ≤ ownSize pr) (pos : 0 < n) :
    inside (p.stackWrite pr) (p.frameBase pr + BitVec.ofNat 64 off) n := by
  have h := offset_nat g.frame_valid fit pos
  change (p.frameBase pr + BitVec.ofNat 64 off).toNat = (p.frameBase pr).toNat + off at h
  have space := g.space
  unfold inside
  rw [g.stack_nat,h,g.frame_nat]
  change _ ∧ _ ≤ _ + totalSize pr
  unfold totalSize at *
  omega

theorem Geometry.frame_align (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) :
    (p.frameBase pr).toNat % 16 = 0 := by
  have ge := g.space
  rw [g.frame_nat]
  cases pr <;> simp only [totalSize,ownSize,Quic.Put24.Contract.Profile.stack] at * <;> omega

theorem Geometry.local_word (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.arg pr) 8 :=
  g.in_frame (by cases pr <;> decide) (by decide)

theorem Geometry.arg_nat (g : Geometry pr p) :
    (p.arg pr).toNat = (p.frameBase pr).toNat + localStart pr :=
  offset_nat g.frame_valid (show localStart pr + 8 ≤ ownSize pr by cases pr <;> decide)
    (by decide : 0 < 8)

end Quic.HandshakeComplete.Registered
