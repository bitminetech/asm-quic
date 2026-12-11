import Expected.QuicSetLossTimerARM64AntiGate
import Proofs.QuicSetLossTimerARM64LossStep

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

set_option maxRecDepth 4000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem sumZero (a : Word) :
    (AddWithCarry64 a 1 false).2.z = decide (a = unset) := by
  change ((AddWithCarry64 a 1 false).1 == 0#64) = _
  rw [noCarryAdd]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  unfold unset
  bv_omega

private def maskFlags (v : Word) (old : PState) : PState :=
  (evalLogical .W64 .ANDS v 8 old).2.getD old

private theorem maskZero (v : Word) (old : PState) :
    (maskFlags v old).z = decide (v &&& 8#64 = 0#64) := rfl

theorem anti_gate_equal : AntiGateExpected := by
  intro base s image running pc readServer readFlags
  let server := s.mem.read64 (serverAddress s)
  let flags := s.mem.read64 (probeFlagsAddress s)
  let a := (s.setPState (AddWithCarry64 (ptr s 21) 1 false).2).setPC (addr base 64)
  let b := a.setPC (addr base 65)
  let c := (b.writeReg64 (.gpr 9) server).setPC (addr base 66)
  let d := c.setPC (addr base 67)
  let e := (d.writeReg64 (.gpr 9) flags).setPC (addr base 68)
  let f := (e.setPState (maskFlags flags e.pstate)).setPC (addr base 69)
  have testMin : a.pstate.z = decide (ptr s 21 = unset) := sumZero _
  have cmnStep {trace final} (rest : Fetched (program base) a trace final) :
      Fetched (program base) s ((addr base 63, [], []) :: trace) final := by
    refine fetchedAt ⟨63, by decide⟩ image running pc
      (i := .addSubImm .W64 .ADDS .xzr (.gpr 21) 1 false) (by decide +kernel)
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := a) ?_ rest
    simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, State.setPC, State.setPState,
      addr, a, pc, BitVec.add_assoc, ptr]
  by_cases absent : ptr s 21 = unset
  · have minClear (trace : List Event) {final} (rest : Fetched (program base) c trace final) :
        Fetched (program base) s ([(addr base 63, [], []), (addr base 64, [], []),
          (addr base 65, [(serverAddress s, 8)], [])] ++ trace) final := by
      refine cmnStep ?_
      refine fetchedAt ⟨64, by decide⟩ image running rfl (i := .bCond .NE 96)
        (by decide +kernel) rfl (t := b) ?_ ?_
      · have bit := testMin.trans (decide_eq_true absent)
        simp only [Program.evalInst, execInstWithSvc, ConditionHolds, bit, Bool.not_true,
          Bool.false_eq_true, if_false]
        simp [a, b, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
      refine fetchedAt ⟨65, by decide⟩ image running rfl
        (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16))
        (by decide +kernel) rfl (t := c) ?_ rest
      have word := Quic.Rd8.ARM64.wordLoad base b 9 19 16 (readServer absent)
      change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
      rw [word]
      simp [a, b, c, server, serverAddress, ptr, State.advancePC, State.setPC, State.setPState,
        State.writeReg64, State.writeReg, State.readReg64, addr, BitVec.add_assoc]
    by_cases client : server = 0#64
    · have isClient : s.mem.read64 (serverAddress s) = 0#64 := client
      have readConfirmed := readFlags absent isClient
      have clientPath {trace final} (rest : Fetched (program base) f trace final) :
          Fetched (program base) s ([(addr base 63, [], []), (addr base 64, [], []),
            (addr base 65, [(serverAddress s, 8)], []), (addr base 66, [], []),
            (addr base 67, [(probeFlagsAddress s, 8)], []), (addr base 68, [], [])] ++ trace) final := by
        refine minClear _ ?_
        refine fetchedAt ⟨66, by decide⟩ image running rfl
          (i := .cbz .W64 true (.gpr 9) 88) (by decide +kernel) rfl (t := d) ?_ ?_
        · have value : c.readReg64 (.gpr 9) = 0#64 := client
          simp only [Program.evalInst, execInstWithSvc, State.readReg]
          rw [value]
          simp only [beq_self_eq_true, if_true, bne_self_eq_false, Bool.false_eq_true, if_false]
          simp [c, d, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
        refine fetchedAt ⟨67, by decide⟩ image running rfl
          (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72))
          (by decide +kernel) rfl (t := e) ?_ ?_
        · have word := Quic.Rd8.ARM64.wordLoad base d 9 19 72 readConfirmed
          change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
          rw [word]
          simp [a, b, c, d, e, flags, probeFlagsAddress, ptr, State.advancePC, State.setPC,
            State.setPState, State.writeReg64, State.writeReg, State.readReg64,
            RegFile.read, RegFile.write, addr, BitVec.add_assoc]
        refine fetchedAt ⟨68, by decide⟩ image running rfl
          (i := .logicalImm .W64 .ANDS .xzr (.gpr 9) 8) (by decide +kernel) rfl (t := f) ?_ rest
        simp [Program.evalInst, execInstWithSvc, execLogicalImm, maskFlags,
          State.readReg, State.readReg64, RegFile.read, RegFile.write,
          State.writeReg, State.writeReg64, evalLogical, e, f, State.advancePC,
          State.setPC, State.setPState, addr, BitVec.add_assoc]
      by_cases missing : flags &&& 8#64 = 0#64
      · have accepted : antiEligible s := ⟨absent, isClient, missing⟩
        let g := f.setPC (addr base 70)
        let h := (g.writeReg64 .x0 (ptr s 19)).setPC (addr base 71)
        let t := (h.writeReg64 .x1 0).setPC (addr base 72)
        refine ⟨t, ?_, ?_, running, rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
        · rw [antiGateTrace, if_neg (by simpa using absent), if_neg (by simpa using isClient),
            if_pos accepted]
          refine clientPath ?_
          refine fetchedAt ⟨69, by decide⟩ image running rfl (i := .bCond .NE 76)
            (by decide +kernel) rfl (t := g) ?_ ?_
          · have bit := (maskZero flags e.pstate).trans (decide_eq_true missing)
            simp only [Program.evalInst, execInstWithSvc, ConditionHolds, show f.pstate.z = true from bit,
              Bool.not_true, Bool.false_eq_true, if_false]
            simp [f, g, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
          refine fetchedAt ⟨70, by decide⟩ image running rfl
            (i := .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0)
            (by decide +kernel) rfl (t := h) ?_ ?_
          · simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, ptr,
              h, g, f, e, d, c, b, a, State.writeReg64, State.writeReg, State.readReg,
              State.readReg64, State.advancePC, State.setPC, State.setPState, RegFile.read,
              RegFile.write, addr, BitVec.add_assoc]
          refine fetchedAt ⟨71, by decide⟩ image running rfl
            (i := .moveWide .W64 .MOVZ .x1 0 0) (by decide +kernel) rfl ?_ (.done _)
          simp [Program.evalInst, execInstWithSvc, h, t, State.advancePC, State.setPC,
            State.writeReg64, State.writeReg, addr, BitVec.add_assoc]
        · rw [if_pos accepted]
          rfl
        · intro reg ne0 ne1 ne9
          simp [t, h, g, f, e, d, c, b, a, ptr, State.setPC, State.setPState,
            State.writeReg64, State.readReg64, RegFile.read, RegFile.write, ne0, ne1, ne9]
      · have rejected : ¬antiEligible s := fun h => missing h.2.2
        let t := f.setPC (addr base 88)
        refine ⟨t, ?_, ?_, running, rfl, rfl, ?_, fun impossible => False.elim (rejected impossible)⟩
        · rw [antiGateTrace, if_neg (by simpa using absent), if_neg (by simpa using isClient),
            if_neg rejected, List.append_nil]
          refine clientPath ?_
          refine fetchedAt ⟨69, by decide⟩ image running rfl (i := .bCond .NE 76)
            (by decide +kernel) rfl ?_ (.done _)
          have bit := (maskZero flags e.pstate).trans (decide_eq_false missing)
          simp only [Program.evalInst, execInstWithSvc, ConditionHolds, show f.pstate.z = false from bit,
            Bool.not_false, if_true]
          simp [f, t, State.setPC, State.setPState, addr, BitVec.add_assoc]
        · rw [if_neg rejected]
          rfl
        · intro reg ne0 ne1 ne9
          simp [t, f, e, d, c, b, a, ptr, State.setPC, State.setPState,
            State.writeReg64, State.readReg64, RegFile.read, RegFile.write, ne9]
    · have isServer : s.mem.read64 (serverAddress s) ≠ 0#64 := client
      have rejected : ¬antiEligible s := fun h => client h.2.1
      let t := c.setPC (addr base 88)
      refine ⟨t, ?_, ?_, running, rfl, rfl, ?_, fun impossible => False.elim (rejected impossible)⟩
      · rw [antiGateTrace, if_neg (by simpa using absent), if_pos isServer, List.append_nil]
        refine minClear _ ?_
        refine fetchedAt ⟨66, by decide⟩ image running rfl
          (i := .cbz .W64 true (.gpr 9) 88) (by decide +kernel) rfl ?_ (.done _)
        have value : c.readReg64 (.gpr 9) ≠ 0#64 := client
        simp only [Program.evalInst, execInstWithSvc, State.readReg]
        have bit : (c.readReg64 (.gpr 9) == 0#64) = false := by
          exact beq_eq_false_iff_ne.mpr value
        rw [bit]
        simp
        simp [c, t, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
      · rw [if_neg rejected]
        rfl
      · intro reg ne0 ne1 ne9
        simp [t, c, b, a, ptr, State.setPC, State.setPState, State.writeReg64, State.readReg64,
          RegFile.read, RegFile.write, ne9]
  · have rejected : ¬antiEligible s := fun h => absent h.1
    let t := a.setPC (addr base 88)
    refine ⟨t, ?_, ?_, running, rfl, rfl, fun _ _ _ _ => rfl,
      fun impossible => False.elim (rejected impossible)⟩
    · rw [antiGateTrace, if_pos absent, List.append_nil]
      refine cmnStep ?_
      refine fetchedAt ⟨64, by decide⟩ image running rfl (i := .bCond .NE 96)
        (by decide +kernel) rfl ?_ (.done _)
      have bit := testMin.trans (decide_eq_false absent)
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds, bit, Bool.not_false, if_true]
      simp [t, a, State.setPC, State.setPState, addr, BitVec.add_assoc]
    · rw [if_neg rejected]
      rfl

end Quic.SetLossTimer.ARM64
