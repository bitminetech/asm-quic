import Expected.QuicSetLossTimerRFCARM64ProbeUpdate
import Proofs.QuicSetLossTimerRFCARM64LossStep

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.Rd8.ARM64 (compareFlags compareCarry)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem probe_next_equal : ProbeNextExpected := by
  intro base s image running pc bound
  let next := ptr s 20 + 1
  let s61 := (s.writeReg64 (.gpr 20) next).setPC (addr base 75)
  let s62 := (s61.setPState (compareFlags next 3)).setPC (addr base 76)
  let t := s62.setPC (addr base (if (ptr s 20).toNat < 2 then 41 else 77))
  have keep (reg : BitVec 5) (ne : reg ≠ 20#5) : ptr t reg = ptr s reg := by
    simp [t, s62, s61, ptr, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, ne]
  refine ⟨t, ?_, rfl, rfl, running, rfl, rfl, keep⟩
  refine fetchedAt ⟨74, by decide⟩ image running pc
    (i := .addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1 false) (by decide +kernel)
    (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := s61) ?_ ?_
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd,
      s61, next, addr, ptr, State.advancePC, State.setPC, State.writeReg64, State.writeReg,
      State.readReg, State.readReg64, pc, BitVec.add_assoc]
  refine fetchedAt ⟨75, by decide⟩ image running rfl
    (i := .addSubImm .W64 .SUBS .xzr (.gpr 20) 3 false) (by decide +kernel)
    rfl (t := s62) ?_ ?_
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, s62, s61, addr, ptr,
      State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg,
      State.readReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  refine fetchedAt ⟨76, by decide⟩ image running rfl (i := .bCond .CC (-140))
    (by decide +kernel) rfl (t := t) ?_ (.done _)
  have flags : s62.pstate = compareFlags next 3 := rfl
  have counter : next.toNat = (ptr s 20).toNat + 1 := by
    change (ptr s 20 + 1).toNat = _
    rw [BitVec.toNat_add]
    change ((ptr s 20).toNat + 1) % (2^64) = _
    exact Nat.mod_eq_of_lt (by omega)
  have test : next.toNat < 3 ↔ (ptr s 20).toNat < 2 := by omega
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry]
  change (if (!(decide (3 ≤ next.toNat))) = true then s62.setPC (s62.pc + (-140)) else s62.advancePC) = t
  by_cases continues : (ptr s 20#5).toNat < 2
  · have notGe : ¬3 ≤ next.toNat := Nat.not_le.mpr (test.mpr continues)
    simp [continues, notGe, s62, t, addr, State.setPC, State.setPState, BitVec.add_assoc]
  · have ge : 3 ≤ next.toNat := Nat.le_of_not_gt (fun h => continues (test.mp h))
    simp [continues, ge, s62, t, addr, State.setPC, State.setPState, State.advancePC, BitVec.add_assoc]

theorem probe_update_equal : ProbeUpdateExpected := by
  intro base s image running pc bound
  let flags := compareFlags (ptr s 9) (ptr s 21)
  let min := earlier (ptr s 9) (ptr s 21)
  let u := (s.setPState flags).setPC (addr base 73)
  let v := (u.writeReg64 (.gpr 21) min).setPC (addr base 74)
  have count : ptr v 20 = ptr s 20 := rfl
  obtain ⟨t, trail, dest, mem, alive, sp, updated, kept⟩ :=
    probe_next_equal base v image running rfl (count ▸ bound)
  have keep21 : ptr t 21 = min := kept 21 (by decide)
  have keepOther (reg : BitVec 5) (a : reg ≠ 20#5) (b : reg ≠ 21#5) :
      ptr t reg = ptr s reg := by
    rw [kept reg a]
    simp [v, u, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      ptr, RegFile.read, RegFile.write, b]
  refine ⟨t, ?_, ?_, mem, alive, sp, keep21, updated, keepOther⟩
  · refine fetchedAt ⟨72, by decide⟩ image running pc
      (i := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 21) .LSL 0) (by decide +kernel)
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := u) ?_ ?_
    · simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags,
        u, flags, addr, ptr, State.advancePC, State.setPC, State.writeReg64, State.writeReg,
        State.readReg, State.readReg64, State.setPState, pc, BitVec.add_assoc]
    refine fetchedAt ⟨73, by decide⟩ image running rfl
      (i := .condSelect .W64 .CSEL (.gpr 21) (.gpr 9) (.gpr 21) .CC)
      (by decide +kernel) rfl (t := v) ?_ trail
    have minStep : (program base).evalInst
        (.condSelect .W64 .CSEL (.gpr 21) (.gpr 9) (.gpr 21) .CC) u =
        (u.writeReg64 (.gpr 21) (earlier (ptr u 9) (ptr u 21))).advancePC := by
      have key : u.pstate.c = false ↔ (ptr u 9).toNat < (ptr u 21).toNat := by
        change flags.c = false ↔ (ptr s 9).toNat < (ptr s 21).toNat
        simp [flags, compareCarry]
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, earlier, key, State.readReg]
      split <;> rfl
    rw [minStep]
    change (u.writeReg64 (.gpr 21) min).advancePC = v
    simp [State.advancePC, State.setPC, State.writeReg64, u, v, addr, BitVec.add_assoc]
  · simpa only [count] using dest

theorem anti_deadlock_update_equal : AntiDeadlockUpdateExpected := by
  intro base s image running pc
  refine fetchedAt ⟨106, by decide⟩ image running pc
    (i := .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 9) .LSL 0) (by decide +kernel)
    (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) ?_ (.done _)
  simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, addr, ptr,
    State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg,
    State.readReg64, pc, BitVec.add_assoc]

end Quic.SetLossTimer.RFC9002.ARM64
