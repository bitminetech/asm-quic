import Proofs.QuicOnLossTimerARM64Found
import Proofs.QuicOnLossTimerCursor
import Proofs.QuicStreamDropRxWords
import Proofs.QuicOnLossTimerARM64Begin


namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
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

theorem equalWords (a b : Address) :
    ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = decide (a = b) := by
  change (AddWithCarry64 a (~~~b) true).2.z = _
  rw [compareZero]
  apply Bool.eq_iff_iff.mpr
  simp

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


open Quic.SetLossTimer (Space spaceBase unset)

variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def times (a : Invocation os) := lossTime a.b (original a)

structure Leader (a : Invocation os) (s : State) (i : Address) (best : Option Space) : Prop where
  index : reg s 20 = i
  minimum : reg s 21 = low (times a) best
  chosen : ∀ q : Space, best = some q → reg s 22 = q.id

structure Scan (a : Invocation os) (s : State) (pc : Nat) (i : Address) (best : Option Space) : Prop where
  ready : Ready a s pc
  lead : Leader a s i best

theorem Started.scan (h : Started a s) :
    Scan a s 40 0 none :=
  ⟨h.toReady,h.index,h.minimum,by simp⟩

theorem Leader.cross (h : Leader a s i best) (same : Across s t) :
    Leader a t i best := by
  refine ⟨same.1.trans h.index,same.2.1.trans h.minimum,fun q eq => same.2.2.1.trans (h.chosen q eq)⟩

theorem Found.base {u : State} (h : Found a q.id pc u s) :
    reg s 0 = spaceBase a.b.connection q := by
  have val := h.value
  rw [addressOf,decoder] at val
  exact val

end Quic.OnLossTimer.ARM64
