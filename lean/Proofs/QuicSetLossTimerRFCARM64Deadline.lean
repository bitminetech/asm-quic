import Expected.QuicSetLossTimerRFCARM64Deadline
import Proofs.QuicSetLossTimerArithmetic
import Proofs.QuicSetLossTimerRFCARM64LossStep

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private def additionFlags (a b : Word) : PState := (AddWithCarry64 a b false).2

private theorem additionCarry (a b : Word) :
    (additionFlags a b).c = decide (2^64 ≤ a.toNat + b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  rw [Nat.add_comm b.toNat a.toNat]

private theorem cmnZero (a : Word) : (additionFlags a 1).z = decide (a = unset) := by
  change ((AddWithCarry64 a 1 false).1 == 0#64) = _
  rw [noCarryAdd]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  unfold unset
  bv_omega

private theorem addDeadline (a b : Word) : deadline a b.toNat =
    if 2^64 ≤ a.toNat + b.toNat ∨ a + b = unset then latest else a + b := by
  rw [deadline_checked]
  have ha := a.isLt
  have hb := b.isLt
  have carry : (a+b).toNat < b.toNat ↔ 2^64 ≤ a.toNat + b.toNat := by
    rw [BitVec.toNat_add]
    omega
  by_cases over : 2^64 ≤ a.toNat + b.toNat
  · rw [if_pos (Or.inl (carry.mpr over)), if_pos (Or.inl over)]
  · have clear : ¬(a+b).toNat < b.toNat := fun h => over (carry.mp h)
    simp only [over, clear, false_or]

private theorem branchPC (base : Word) (i n : Nat) :
    addr base i + BitVec.ofNat 64 (4 * n) = addr base (i + n) := by
  simp [addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem stepPC (base : Word) (i : Nat) :
    addr base i + 4#64 = addr base (i + 1) := branchPC base i 1

private theorem deadlineSegment (base : Word) (s : State) (i : Nat) (bound : i + 4 < words.length)
    (adds : decode words[i] = some (.addSubShift .W64 .ADDS (.gpr 9) (.gpr 9) .x0 .LSL 0))
    (bcs : decode words[i+1] = some (.bCond .CS 12))
    (cmn : decode words[i+2] = some (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false))
    (bne : decode words[i+3] = some (.bCond .NE 8))
    (movn : decode words[i+4] = some (.moveWide .W64 .MOVN (.gpr 9) 1 0))
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base i) :
    let origin := ptr s 9
    let period := ptr s 0
    let carry := 2^64 ≤ origin.toNat + period.toNat
    let sentinel := origin + period = unset
    let plain := fun n => (addr base n, [], [])
    let trace := [plain i, plain (i + 1)] ++
      (if carry then [] else [plain (i + 2), plain (i + 3)]) ++
      (if carry ∨ sentinel then [plain (i + 4)] else [])
    ∃ t, Retired (program base) s trace t ∧
      t.pc = addr base (i+5) ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ptr t 9 = deadline origin period.toNat ∧
      ∀ reg : BitVec 5, reg ≠ 9 → ptr t reg = ptr s reg := by
  let a := ptr s 9
  let b := ptr s 0
  let sum := a+b
  let carry := 2^64 ≤ a.toNat + b.toNat
  let sentinel := sum = unset
  let u := ((s.writeReg64 (.gpr 9) sum).setPState (additionFlags a b)).setPC (addr base (i+1))
  let v := u.setPC (addr base (i+2))
  let w := (v.setPState (additionFlags sum 1)).setPC (addr base (i+3))
  let clamped := if carry ∨ sentinel then latest else sum
  let f := if carry then additionFlags a b else additionFlags sum 1
  let z := ((s.writeReg64 (.gpr 9) clamped).setPState f).setPC (addr base (i+5))
  have result : ptr z 9 = deadline a b.toNat := by
    change clamped = _
    exact (addDeadline _ _).symm
  have keep (reg : BitVec 5) (ne : reg ≠ 9#5) : ptr z reg = ptr s reg := by
    simp [z, ptr, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, ne]
  refine ⟨z, ?_, rfl, running, rfl, rfl, result, keep⟩
  change Retired (program base) s
    ([(addr base i, [], []), (addr base (i+1), [], [])] ++
      (if carry then [] else [(addr base (i+2), [], []), (addr base (i+3), [], [])]) ++
      (if carry ∨ sentinel then [(addr base (i+4), [], [])] else [])) z
  refine fetchedAt ⟨i, by omega⟩ image running pc adds
    (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := u) ?_ ?_
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, ptr, noCarryAdd, u, sum, a, b, additionFlags,
      State.advancePC, State.setPC, State.writeReg64, State.setPState, pc, stepPC]
  have carryFlag : u.pstate.c = decide carry := additionCarry a b
  have zeroFlag : w.pstate.z = decide sentinel := cmnZero sum
  have jumpCarry : addr base (i+1) + 12#64 = addr base (i+4) := by
    simpa [Nat.add_assoc] using branchPC base (i+1) 3
  have jumpFinite : addr base (i+3) + 8#64 = addr base (i+5) := by
    simpa [Nat.add_assoc] using branchPC base (i+3) 2
  by_cases over : carry
  · simp only [over, if_true, true_or, List.append_nil, List.cons_append, List.nil_append]
    let sat := u.setPC (addr base (i+4))
    refine fetchedAt ⟨i+1, by omega⟩ image running rfl bcs rfl (t := sat) ?_ ?_
    · have bit : u.pstate.c = true := carryFlag.trans (decide_eq_true over)
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, bit, sat, State.setPC]
      exact jumpCarry
    refine fetchedAt ⟨i+4, by omega⟩ image running rfl movn rfl ?_ (.done _)
    simp [Program.evalInst, execInstWithSvc, sat, u, z, f, clamped, over, latest,
      State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setPState,
      stepPC, Nat.add_assoc, RegFile.write]
    funext reg
    by_cases h : reg = 9#5 <;> simp [h]
  · simp only [over, if_false, false_or, List.cons_append, List.nil_append]
    refine fetchedAt ⟨i+1, by omega⟩ image running rfl bcs rfl (t := v) ?_ ?_
    · have bit : u.pstate.c = false := carryFlag.trans (decide_eq_false over)
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, bit, v, State.setPC,
        State.advancePC]
      exact stepPC base (i+1)
    refine fetchedAt ⟨i+2, by omega⟩ image running rfl cmn rfl (t := w) ?_ ?_
    · simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.readReg64,
        State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState,
        additionFlags, v, u, w, RegFile.read, RegFile.write, stepPC, Nat.add_assoc]
    by_cases mark : sentinel
    · simp only [mark, if_true]
      let sat := w.setPC (addr base (i+4))
      refine fetchedAt ⟨i+3, by omega⟩ image running rfl bne rfl (t := sat) ?_ ?_
      · have bit : w.pstate.z = true := zeroFlag.trans (decide_eq_true mark)
        simp [Program.evalInst, execInstWithSvc, ConditionHolds, bit, sat, State.setPC,
          State.advancePC]
        exact stepPC base (i+3)
      refine fetchedAt ⟨i+4, by omega⟩ image running rfl movn rfl ?_ (.done _)
      simp [Program.evalInst, execInstWithSvc, sat, v, w, u, z, f, clamped, over, mark, latest,
        State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setPState,
        stepPC, Nat.add_assoc, RegFile.write]
      funext reg
      by_cases h : reg = 9#5 <;> simp [h]
    · simp only [mark, if_false]
      refine fetchedAt ⟨i+3, by omega⟩ image running rfl bne rfl ?_ (.done _)
      have bit : w.pstate.z = false := zeroFlag.trans (decide_eq_false mark)
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds, bit, Bool.not_false,
        if_true]
      simp [v, w, u, z, f, clamped, over, mark, State.setPC, State.setPState, jumpFinite]

theorem deadline_segment_equal : DeadlineExpected := by
  intro path base s image running pc
  cases path <;>
    apply deadlineSegment base s _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) image running pc

end Quic.SetLossTimer.RFC9002.ARM64
