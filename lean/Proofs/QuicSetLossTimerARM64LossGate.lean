import Expected.QuicSetLossTimerARM64LossGate
import Proofs.QuicSetLossTimerARM64LossStep

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.Rd8.ARM64 (compareFlags compareCarry)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem sumZero (a : Word) :
    (AddWithCarry64 a 1 false).2.z = decide (a = unset) := by
  change ((AddWithCarry64 a 1 false).1 == 0#64) = _
  rw [noCarryAdd]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  unfold unset
  bv_omega

theorem loss_gate_equal : LossGateExpected := by
  intro base s image running pc readable
  let value := s.mem.read64 (lossGateAddress s)
  let a := (s.setPState (AddWithCarry64 (ptr s 21) 1 false).2).setPC (addr base 22)
  let b := a.setPC (addr base 23)
  let c := (b.writeReg64 (.gpr 9) value).setPC (addr base 24)
  let d := (c.setPState (compareFlags value 3)).setPC (addr base 25)
  let e := d.setPC (addr base 26)
  have cmpZero : a.pstate.z = decide (ptr s 21 = unset) := sumZero _
  have cmpCarry : d.pstate.c = decide (3 ≤ value.toNat) := compareCarry value 3
  have first {trail final} (rest : Fetched (program base) a trail final) :
      Fetched (program base) s ((addr base 21, [], []) :: trail) final := by
    refine fetchedAt ⟨21, by decide⟩ image running pc
      (i := .addSubImm .W64 .ADDS .xzr (.gpr 21) 1 false) (by decide +kernel)
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := a) ?_ rest
    simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, State.setPC, State.setPState,
      AddrMode.baseReg, addr, a, pc, BitVec.add_assoc, ptr]
  by_cases absent : ptr s 21 = unset
  · have zero : a.pstate.z = true := cmpZero.trans (decide_eq_true absent)
    have proceed {trail final} (rest : Fetched (program base) d trail final) :
        Fetched (program base) s
          ([(addr base 21, [], []), (addr base 22, [], []),
            (addr base 23, [(lossGateAddress s, 8)], []), (addr base 24, [], [])] ++ trail) final := by
      refine first ?_
      refine fetchedAt ⟨22, by decide⟩ image running rfl (i := .bCond .NE 264)
        (by decide +kernel) rfl (t := b) ?_ ?_
      · simp only [Program.evalInst, execInstWithSvc, ConditionHolds, zero, Bool.not_true,
          Bool.false_eq_true, if_false]
        simp [a, b, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
      refine fetchedAt ⟨23, by decide⟩ image running rfl
        (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8))
        (by decide +kernel) rfl (t := c) ?_ ?_
      · have word := Quic.Rd8.ARM64.wordLoad base b 9 19 8 (readable absent)
        change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
        rw [word]
        simp [a, b, c, value, lossGateAddress, ptr, State.advancePC, State.setPC,
          State.setPState, State.writeReg64, State.writeReg, State.readReg64, addr, BitVec.add_assoc]
      refine fetchedAt ⟨24, by decide⟩ image running rfl
        (i := .addSubImm .W64 .SUBS .xzr (.gpr 9) 3 false) (by decide +kernel)
        rfl (t := d) ?_ rest
      simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, d, c, addr,
        State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg,
        State.readReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
    by_cases scan : value.toNat < 3
    · let t := (e.writeReg64 (.gpr 20) 0).setPC (addr base 27)
      have same (reg : BitVec 5) (r9 : reg ≠ 9#5) (r20 : reg ≠ 20#5) : ptr t reg = ptr s reg := by
        simp [t, e, d, c, b, a, ptr, State.setPC, State.setPState, State.writeReg64,
          State.readReg64, RegFile.read, RegFile.write, r9, r20]
      refine ⟨t, ?_, ?_, running, rfl, rfl, fun _ => rfl, same⟩
      · have cond : (s.mem.read64 (lossGateAddress s)).toNat < 3 := scan
        simp only [lossGateTrace, absent, not_true_eq_false, if_false, cond, if_true]
        refine proceed ?_
        refine fetchedAt ⟨25, by decide⟩ image running rfl (i := .bCond .CS 252)
          (by decide +kernel) rfl (t := e) ?_ ?_
        · have flag := cmpCarry.trans (decide_eq_false (Nat.not_le.mpr scan))
          simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flag,
            Bool.false_eq_true, if_false]
          simp [e, d, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
        refine fetchedAt ⟨26, by decide⟩ image running rfl
          (i := .moveWide .W64 .MOVZ (.gpr 20) 0 0) (by decide +kernel)
          rfl ?_ (.done _)
        simp [Program.evalInst, execInstWithSvc, e, t, State.advancePC,
          State.setPC, State.writeReg64, State.writeReg, addr, BitVec.add_assoc]
      · change t.pc = addr base (if ptr s 21 = unset ∧ value.toNat < 3 then 27 else 88)
        simp only [absent, true_and, scan, if_true]
        rfl
    · let t := d.setPC (addr base 88)
      have same (reg : BitVec 5) (r9 : reg ≠ 9#5) (_ : reg ≠ 20#5) : ptr t reg = ptr s reg := by
        simp [t, d, c, b, a, ptr, State.setPC, State.setPState, State.writeReg64,
          State.readReg64, RegFile.read, RegFile.write, r9]
      refine ⟨t, ?_, ?_, running, rfl, rfl, ?_, same⟩
      · have cond : ¬(s.mem.read64 (lossGateAddress s)).toNat < 3 := scan
        simp only [lossGateTrace, absent, not_true_eq_false, if_false, cond, List.append_nil]
        refine proceed ?_
        refine fetchedAt ⟨25, by decide⟩ image running rfl (i := .bCond .CS 252)
          (by decide +kernel) rfl ?_ (.done _)
        have flag := cmpCarry.trans (decide_eq_true (Nat.le_of_not_gt scan))
        simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flag, if_true]
        simp [t, d, State.setPC, State.setPState, addr, BitVec.add_assoc]
      · change t.pc = addr base (if ptr s 21 = unset ∧ value.toNat < 3 then 27 else 88)
        simp only [absent, true_and, scan, if_false]
        rfl
      · exact fun h => False.elim (scan h.2)
  · let t := a.setPC (addr base 88)
    refine ⟨t, ?_, ?_, running, rfl, rfl, ?_, fun _ _ _ => rfl⟩
    · rw [lossGateTrace, if_pos absent, List.append_nil]
      refine first ?_
      refine fetchedAt ⟨22, by decide⟩ image running rfl (i := .bCond .NE 264)
        (by decide +kernel) rfl ?_ (.done _)
      have zero : a.pstate.z = false := cmpZero.trans (decide_eq_false absent)
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds, zero, Bool.not_false, if_true]
      simp [t, a, State.setPC, State.setPState, addr, BitVec.add_assoc]
    · simp only [absent, false_and, if_false]
      rfl
    · exact fun h => False.elim (absent h.1)

end Quic.SetLossTimer.ARM64
