import Proofs.QuicSegmentAddARM64Begin


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

private theorem compareZero (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  have left := a.isLt
  have right := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, beq_iff_eq, if_true]
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_not,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
  have upper : 2 ^ 65 = 36893488147419103232 := rfl
  have lower : 2 ^ 64 = 18446744073709551616 := rfl
  rw [upper, lower] at *
  omega

private theorem comparisonCarry (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsignedHi (left right : Address) :
    ConditionHolds .HI (AddWithCarry64 left (~~~right) true).2 =
      decide (right.toNat < left.toNat) := by
  change ((AddWithCarry64 left (~~~right) true).2.c &&
    !(AddWithCarry64 left (~~~right) true).2.z) = _
  rw [comparisonCarry, compareZero]
  have equiv : (left == right) = decide (left.toNat = right.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.toNat_inj]
  rw [equiv]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem unsignedGE (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) :=
  comparisonCarry a b


theorem unsignedLT (a b : Address) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (! (AddWithCarry64 a (~~~b) true).2.c) = _
  rw [comparisonCarry]
  by_cases h : b.toNat ≤ a.toNat
  · rw [decide_eq_true h,decide_eq_false (Nat.not_lt.mpr h)];rfl
  · rw [decide_eq_false h,decide_eq_true (Nat.lt_of_not_ge h)];rfl

structure Linked (a : Invocation os) (s : State) (m : Bytes)
    (pos anchor node off : Nat) : Prop where
  iter : Iteration a s off m pos anchor
  successor : reg s 25 = BitVec.ofNat 64 node

structure Inspect (a : Invocation os) (s : State) (m : Bytes)
    (pos anchor node off : Nat) : Prop where
  link : Linked a s m pos anchor node off
  addr : reg s 9 = a.b.state + BitVec.ofNat 64 (node)
  low : reg s 10 = BitVec.ofNat 64 (left a.x.arena node)
  high : reg s 11 = BitVec.ofNat 64 (right a.x.arena node)

end Quic.SegmentAdd.ARM64
