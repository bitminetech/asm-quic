import Proofs.QuicDetectLossBinding
import Proofs.QuicDetectLossIsolation
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {n b j : Nat}

theorem Geometry.work_nat (g : Geometry pr p) :
    (p.work pr).toNat = (p.frameBase pr).toNat + workStart pr :=
  Quic.HeapAlloc.Registered.offset_nat g.frame_valid
    (by change workStart pr + 32 ≤ ownSize pr; cases pr <;> decide) (by decide : 0 < 32)

theorem Geometry.work_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.work pr) 32 :=
  g.in_frame (by cases pr <;> decide) (by decide)

theorem Geometry.work_align (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) :
    (p.work pr).toNat % 8 = 0 := by
  rw [g.work_nat]
  have base := g.frame_align align
  cases pr <;> simp only [workStart,localStart] <;> omega

def childStack (p : Buffers) (pr : Profile) (b : Nat) : Region :=
  ⟨p.childSP pr - BitVec.ofNat 64 b,b + pr.stack⟩
def childWrite (p : Buffers) (pr : Profile) (b : Nat) : Region :=
  ⟨p.childSP pr - BitVec.ofNat 64 b,b⟩

structure Loan (pr : Profile) (p : Buffers) (b j : Nat) : Prop where
  depth : b ≤ (p.childSP pr).toNat
  bottom : (p.stackWrite pr).base.toNat ≤ (childStack p pr b).base.toNat
  top : (childStack p pr b).base.toNat + (b + pr.stack) = (p.frameBase pr).toNat
  frame : (p.frameBase pr).toNat ≤ (p.work pr).toNat
  args : inside (p.stackWrite pr) (p.work pr) j
  limit : (p.stackWrite pr).Valid

theorem Geometry.loan (g : Geometry pr p) (bound : b ≤ RecordGone.Registered.totalSize pr)
    (len : j ≤ 32) : Loan pr p b j := by
  have hi := g.child_nat
  have eq := g.frame_nat
  have space := g.space
  unfold totalSize at space
  have fit : b ≤ (p.childSP pr).toNat := by omega
  have val : (BitVec.ofNat 64 b).toNat = b := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fit (p.childSP pr).isLt)]
  have lo : (childStack p pr b).base.toNat = (p.childSP pr).toNat - b := by
    change (p.childSP pr - BitVec.ofNat 64 b).toNat = _
    rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 b).toNat ≤ (p.childSP pr).toNat;rwa [val]),val]
  refine ⟨fit,?_,?_,?_,⟨g.work_area.1,Nat.le_trans (Nat.add_le_add_left len _) g.work_area.2⟩,
    g.write_valid⟩
  · rw [lo,g.stack_nat];unfold totalSize;omega
  · omega
  · rw [g.work_nat];omega

namespace Loan
variable (h : Loan pr p b j)
include h

theorem insideArg (hit : inside ⟨p.work pr,j⟩ v n) :
    inside (p.stackWrite pr) v n :=
  ⟨Nat.le_trans h.args.1 hit.1,Nat.le_trans hit.2 h.args.2⟩

theorem insideStack (hit : inside (childStack p pr b) v n) :
    inside (p.stackWrite pr) v n :=
  ⟨Nat.le_trans h.bottom hit.1,Nat.le_trans hit.2
    (Nat.le_trans (Nat.le_of_eq h.top) (Nat.le_trans h.frame
      (Nat.le_trans (Nat.le_add_right _ j) h.args.2)))⟩

theorem insideWrite (hit : inside (childWrite p pr b) v n) :
    inside (p.stackWrite pr) v n :=
  h.insideStack ⟨hit.1,Nat.le_trans hit.2 (Nat.add_le_add_left (Nat.le_add_right _ pr.stack) _)⟩

theorem validArg : (Region.mk (p.work pr) j).Valid := Nat.le_trans h.args.2 h.limit

theorem validStack : (childStack p pr b).Valid :=
  Nat.le_trans (Nat.le_of_eq h.top) (Nat.le_trans h.frame
    (Nat.le_trans (Nat.le_add_right _ j) h.validArg))

theorem arg_mem (hit : (Region.mk (p.work pr) j).Contains v) :
    (p.stackWrite pr).Contains v :=
  ⟨Nat.le_trans h.args.1 hit.1,Nat.lt_of_lt_of_le hit.2 h.args.2⟩

theorem stack_mem (hit : (childStack p pr b).Contains v) :
    (p.stackWrite pr).Contains v :=
  ⟨Nat.le_trans h.bottom hit.1,Nat.lt_of_lt_of_le hit.2
    (Nat.le_trans (Nat.le_of_eq h.top) (Nat.le_trans h.frame
      (Nat.le_trans (Nat.le_add_right _ j) h.args.2)))⟩

theorem separate : (Region.mk (p.work pr) j).Disjoint (childStack p pr b) :=
  fun _ x y => Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq h.top) (Nat.le_trans h.frame x.1)) y.2

end Loan

theorem retireLoan (g : Geometry pr p) : Loan pr p (RecordGone.Registered.totalSize pr) 24 :=
  g.loan (Nat.le_refl _) (by decide)

end Quic.DetectLoss.Registered
