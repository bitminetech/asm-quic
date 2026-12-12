import Expected.QuicIdleResetARM64Suffix
import Proofs.QuicIdleResetARM64Math

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

private theorem decodeAt (i : Nat) (h : i < words.length) (x : Instr)
    (ok : decode words[i]! = some x) : decode words[i] = some x := by
  rw [← getElem!_pos words i h]
  exact ok

theorem deadlineClamp (base : Word) (i : Nat) (code : i = 42 ∨ i = 64) (s : State)
    (ip : s.pc = addr base i) (live : s.status = .Running) (image : HasImage base s.mem) :
    Fetched (program base) s [plain base i, plain base (i+1)]
      (atPC base (i+3) (putReg s 9 finite)) := by
  let u := atPC base (i+1) (putReg s 9 finite)
  have valid : i+1 < words.length := by rcases code with rfl | rfl <;> decide
  have mov : Fetched (program base) s [plain base i] u := by
    refine stepMove base i s 9 .MOVN 1 finite (Nat.lt_of_succ_lt valid) image live ip ?_ rfl
    apply decodeAt; rcases code with rfl | rfl <;> decide +kernel
  have jump : Fetched (program base) u [plain base (i+1)]
      (atPC base (i+3) (putReg s 9 finite)) := by
    change Fetched (program base) u [plain base (i+1)] (atPC base (i+3) u)
    refine stepJump base (i+1) (i+3) u 8 valid image live rfl ?_ ?_
    · apply decodeAt; rcases code with rfl | rfl <;> decide +kernel
    · rcases code with rfl | rfl <;> decide
  exact append mov jump

theorem deadlineTail : DeadlineTailExpected := by
  intro base i code s ip live image
  let a := ptr s 9
  let b := ptr s 11
  let sum := a+b
  let q1 := atPC base (i+1) (addFlags s 9 a b)
  have add : Fetched (program base) s [plain base i] q1 := by
    refine stepAdd base i s 9 9 11 ?_ image live ip ?_
    · rcases code with rfl | rfl <;> decide
    · apply decodeAt; rcases code with rfl | rfl <;> decide +kernel
  have carryJump := stepCond base (i+1) (i+4) q1 .CS 12
    (by rcases code with rfl | rfl <;> decide) image live rfl
    (by apply decodeAt; rcases code with rfl | rfl <;> decide +kernel)
    (by rcases code with rfl | rfl <;> decide)
  have pred : ConditionHolds .CS q1.pstate = decide (sum.toNat < b.toNat) := addCarry _ _
  rw [pred] at carryJump
  have clampIndex : i+4 = 42 ∨ i+4 = 64 := by omega
  have ptr1 (r : BitVec 5) (hr : r ≠ 9) : ptr q1 r = ptr s r := setOther s 9 r sum (by decide) hr
  by_cases overflow : sum.toNat < b.toNat
  · let q4 := atPC base (i+4) q1
    let t := atPC base (i+7) (putReg q4 9 finite)
    simp only [overflow, decide_true, if_true] at carryJump
    have clamp := deadlineClamp base (i+4) clampIndex q4 rfl live image
    have indexes : i+4+3 = i+7 ∧ i+4+1 = i+5 := by omega
    rw [indexes.1, indexes.2] at clamp
    refine ⟨t, ?_, rfl, live, rfl, rfl, ?_, ?_⟩
    · change Fetched (program base) s ((deadlineOffsets i a b).map _) t
      simpa only [deadlineOffsets, if_pos (show (a+b).toNat < b.toNat from overflow), List.map_append] using append add (append carryJump clamp)
    · change ptr (putReg q4 9 finite) 9 = reserveDisabled (checkedAdd a b)
      rw [setSelf _ _ _ (by decide), checkedAdd, if_pos overflow]
      rfl
    · intro r hr
      exact (setOther q4 9 r finite (by decide) hr).trans (ptr1 r hr)
  · let q2 := atPC base (i+2) q1
    let q3 := atPC base (i+3) (q2.setPState (AddWithCarry64 sum 1 false).2)
    have q2sum : ptr q2 9 = sum := setSelf s 9 sum (by decide)
    simp only [overflow, decide_false, Bool.false_eq_true, if_false] at carryJump
    have cmn : Fetched (program base) q2 [plain base (i+2)] q3 := by
      refine step1 base (i+2) ?_ q2 q3 (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) ?_
        rfl live image ?_ rfl
      · rcases code with rfl | rfl <;> decide
      · apply decodeAt; rcases code with rfl | rfl <;> decide +kernel
      · change (q2.setPState (AddWithCarry64 (ptr q2 9) 1 false).2).advancePC = _
        rw [q2sum]
        exact pcAdvance base (i+2) (q2.setPState (AddWithCarry64 sum 1 false).2) rfl
    have sentinel := stepCond base (i+3) (i+7) q3 .NE 16
      (by rcases code with rfl | rfl <;> decide) image live rfl
      (by apply decodeAt; rcases code with rfl | rfl <;> decide +kernel)
      (by rcases code with rfl | rfl <;> decide)
    have sentinelTest : ConditionHolds .NE q3.pstate = decide (sum ≠ disabled) := by
      change (!(AddWithCarry64 sum 1 false).2.z) = _
      change (!((AddWithCarry64 sum 1 false).1 == 0#64)) = _
      rw [addResult]
      have cancel : sum+1 = 0#64 ↔ sum = disabled := by
        unfold disabled
        constructor <;> intro h <;> bv_omega
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_true_eq]
      by_cases z : sum = disabled
      · rw [show (sum+1 == 0#64) = true from beq_iff_eq.mpr (cancel.mpr z)]
        simp [z]
      · simp [z]
        exact fun h => z (cancel.mp h)
    rw [sentinelTest] at sentinel
    by_cases sentinelEq : sum = disabled
    · let q4 := atPC base (i+4) q3
      let t := atPC base (i+7) (putReg q4 9 finite)
      have testFalse : decide (sum ≠ disabled) = false := decide_eq_false (by simp [sentinelEq])
      rw [testFalse, if_neg (by decide : ¬(false = true))] at sentinel
      have clamp := deadlineClamp base (i+4) clampIndex q4 rfl live image
      have indexes : i+4+3 = i+7 ∧ i+4+1 = i+5 := by omega
      rw [indexes.1, indexes.2] at clamp
      refine ⟨t, ?_, rfl, live, rfl, rfl, ?_, ?_⟩
      · change Fetched (program base) s ((deadlineOffsets i a b).map _) t
        simpa only [deadlineOffsets, if_neg (show ¬(a+b).toNat < b.toNat from overflow), if_pos (show a+b = disabled from sentinelEq), List.map_append] using
          append add (append carryJump (append cmn (append sentinel clamp)))
      · change ptr (putReg q4 9 finite) 9 = reserveDisabled (checkedAdd a b)
        rw [setSelf _ _ _ (by decide), checkedAdd, if_neg overflow]
        change finite = if sum = disabled then finite else sum
        rw [if_pos sentinelEq]
      · intro r hr
        exact (setOther q4 9 r finite (by decide) hr).trans (ptr1 r hr)
    · let t := atPC base (i+7) q3
      rw [decide_eq_true sentinelEq, if_pos rfl] at sentinel
      refine ⟨t, ?_, rfl, live, rfl, rfl, ?_, ptr1⟩
      · change Fetched (program base) s ((deadlineOffsets i a b).map _) t
        simpa only [deadlineOffsets, if_neg (show ¬(a+b).toNat < b.toNat from overflow), if_neg (show a+b ≠ disabled from sentinelEq), List.map_append] using
          append add (append carryJump (append cmn sentinel))
      · change ptr q2 9 = reserveDisabled (checkedAdd a b)
        rw [q2sum, checkedAdd, if_neg overflow]
        change sum = if sum = disabled then finite else sum
        rw [if_neg sentinelEq]

end Quic.IdleReset.ARM64
