import Proofs.QuicOnAckARM64Compare

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)


theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsignedBelow (x y : Address) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2) = _
  rw [unsignedCarry]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,show ¬ y.toNat ≤ x.toNat by omega]
  · simp [lt,show y.toNat ≤ x.toNat by omega]

theorem cmpNE (x y : Address) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change (!ConditionHolds .EQ _) = _
  rw [h]
  by_cases eq : x = y <;> simp [eq]


theorem cmnNE (x : Address) :
    ConditionHolds .NE (AddWithCarry64 x 1 false).2 = decide (x ≠ -1) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds,AddWithCarry64,← BitVec.toNat_inj]
  all_goals omega

theorem cmpLE (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  change (!(ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 &&
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2)) = _
  rw [unsignedCarry,cmpNE]
  apply Bool.eq_iff_iff.mpr
  simp [← BitVec.toNat_inj]
  all_goals omega

structure Comparing (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes)
    (s : Arm64.State) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b m (bytes s.mem) (frozen a q m)
  batch : reg s 25 = 0
  ptr : reg s 26 = (k.ptr a.b)
  high : reg s 9 = (largest a.b m)
  old : reg s 10 = (prior a.b m k)

end Quic.OnAck.ARM64
