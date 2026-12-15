import Expected.QuicSetLossTimerRFCARM64AntiSetup
import Proofs.QuicSetLossTimerRFCARM64Fetch
import Proofs.QuicSetLossTimerARM64LossStep

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (noCarryAdd)
set_option maxRecDepth 4000

private theorem minimumZero (a : Word) :
    (AddWithCarry64 a 1 false).2.z = decide (a = unset) := by
  change ((AddWithCarry64 a 1 false).1 == 0#64) = _
  rw [noCarryAdd]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  unfold unset
  bv_omega

theorem minimumGate : MinimumExpected := by
  intro base s image running pc
  let a := (s.setPState (AddWithCarry64 (ptr s 21) 1 false).2).setPC (addr base 78)
  let t := a.setPC (addr base (if ptr s 21 = unset then 79 else 107))
  have testMin : a.pstate.z = decide (ptr s 21 = unset) := minimumZero _
  refine ⟨t, ?_, rfl, running, rfl, rfl, fun _ => rfl⟩
  refine fetchedAt ⟨77, by decide⟩ image running pc
    (i := .addSubImm .W64 .ADDS .xzr (.gpr 21) 1 false) (by decide +kernel) ?_ (t := a) ?_ ?_
  · change (s.pc, [], []) = _
    rw [pc]
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, State.setPC, State.setPState,
      addr, a, pc, BitVec.add_assoc, ptr]
  refine fetchedAt ⟨78, by decide⟩ image running rfl
    (i := .bCond .NE 116) (by decide +kernel) rfl (t := t) ?_ (.done _)
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, testMin]
  by_cases missing : ptr s 21#5 = unset <;>
    simp [missing, a, t, State.setPC, State.setPState, State.advancePC, addr, BitVec.add_assoc]

theorem antiSetup : AntiSetupExpected := by
  intro base s image running pc
  let a := (s.writeReg64 .x0 (ptr s 19)).setPC (addr base 90)
  let t := (a.writeReg64 .x1 0).setPC (addr base 91)
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, rfl, ?_⟩
  · refine fetchedAt ⟨89, by decide⟩ image running pc
      (i := .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0)
      (by decide +kernel) ?_ (t := a) ?_ ?_
    · change (s.pc, [], []) = _
      rw [pc]
    · simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, ptr,
        a, State.writeReg64, State.writeReg, State.readReg, State.readReg64,
        State.advancePC, State.setPC, pc, addr, BitVec.add_assoc]
    refine fetchedAt ⟨90, by decide⟩ image running rfl
      (i := .moveWide .W64 .MOVZ .x1 0 0) (by decide +kernel) rfl (t := t) ?_ (.done _)
    simp [Program.evalInst, execInstWithSvc, a, t, State.advancePC, State.setPC,
      State.writeReg64, State.writeReg, addr, BitVec.add_assoc]
  · intro reg ne0 ne1
    simp [t, a, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, ne0, ne1]

end Quic.SetLossTimer.RFC9002.ARM64
