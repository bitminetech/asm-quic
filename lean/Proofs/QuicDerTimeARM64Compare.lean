import Proofs.QuicDerTimeARM64Finish

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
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

theorem invalidYear (a : Address) :
    ConditionHolds .EQ (AddWithCarry64 a 1 false).2 = decide (a = -1) := by
  change ((AddWithCarry64 a 1 false).1 == 0) = _
  apply Bool.eq_iff_iff.mpr
  simp [AddWithCarry64,BitVec.setWidth_add]
  bv_omega

structure FieldsAt (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  data : Parsed os.profile a.b a.input n 6 (bytes s.mem)

variable {n off : Nat}

theorem fieldPlace (a : Invocation os) (i : Nat) :
    a.b.field os.profile i = frameBase a.b + BitVec.ofNat 64 (112 + i*8) := by
  rw [Buffers.field,stageBase,BitVec.add_assoc,←show BitVec.ofNat 64 96 = 96 by rfl,←BitVec.ofNat_add]
  rw [←Nat.add_assoc]

theorem FieldsAt.read (c : FieldsAt a s n off) (e : Loaded load a) (i : Nat) (lt : i < 6) :
    s.mem.read64 (a.b.field os.profile i) = value a.input n i :=
  (read_word _ _ (subvalid e.geometry.stack (e.geometry.fieldInside lt))).trans (c.data i lt)

end Quic.DerTime.ARM64
