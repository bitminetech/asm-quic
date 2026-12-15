import Expected.QuicSetLossTimerRFCARM64Eligibility
import Proofs.QuicSetLossTimerRFCARM64LossStep

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.Rd8.ARM64 (compareFlags)

set_option maxRecDepth 4000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

private theorem cmpZero (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    bv_omega
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private def maskFlags (v : Word) (old : PState) : PState :=
  (evalLogical .W64 .ANDS v 8 old).2.getD old

private theorem maskZero (v : Word) (old : PState) :
    (maskFlags v old).z = decide (v &&& 8#64 = 0#64) := rfl

private theorem moveWord (base : Word) (s : State) (dst src : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0) s =
      (s.writeReg64 (.gpr dst) (ptr s src)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, ptr,
    State.writeReg64, State.writeReg, State.readReg, State.readReg64]

private theorem eligibility_prefix (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base 46)
    (aligned : s.spAligned = true) (slot : s.mem.canRead (s.sp+56) 8 = true)
    (readable : s.mem.canRead (probeFlightAddress s) 8 = true) :
    let u := (s.writeReg64 .x0 (probeSpaceAddress s)).writeReg64 (.gpr 22) (probeSpaceAddress s)
    let u := u.writeReg64 (.gpr 9) (s.mem.read64 (probeFlightAddress s))
    Retired (program base) s
      [(addr base 46, [(s.sp+56, 8)], []), (addr base 47, [], []), (addr base 48, [], []),
        (addr base 49, [(probeFlightAddress s, 8)], [])]
      (u.setPC (addr base 50)) := by
  let q := s.mem.read64 (s.sp+56)
  let a := (s.writeReg64 .x0 q).setPC (addr base 47)
  let b := (s.writeReg64 .x0 (probeSpaceAddress s)).setPC (addr base 48)
  let c := (b.writeReg64 (.gpr 22) (probeSpaceAddress s)).setPC (addr base 49)
  refine fetchedAt ⟨46, by decide⟩ image running pc
    (i := .ldr .W64 .X64 false .x0 (.Offset .sp 56)) (by decide +kernel)
    (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := a) ?_ ?_
  · change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead (s.sp+56) 8) then _ else _) = _
    rw [slot]
    change (s.writeReg64 .x0 q).advancePC = a
    simp [a, State.advancePC, State.setPC, State.writeReg64, State.writeReg, pc, addr, BitVec.add_assoc]
  refine fetchedAt ⟨47, by decide⟩ image running rfl
    (i := .addSubShift .W64 .ADD .x0 (.gpr 19) .x0 .LSL 0) (by decide +kernel)
    rfl (t := b) ?_ ?_
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, noCarryAdd,
      a, b, q, probeSpaceAddress, ptr, State.advancePC, State.setPC, State.writeReg64,
      State.writeReg, State.readReg, State.readReg64, RegFile.read, RegFile.write, addr, BitVec.add_assoc]
    funext reg
    by_cases h : reg = 0#5 <;> simp [h]
  refine fetchedAt ⟨48, by decide⟩ image running rfl
    (i := .logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0) (by decide +kernel)
    rfl (t := c) ?_ ?_
  · have step := moveWord base b 22 0
    change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) b = c
    rw [step]
    simp [b, c, ptr, State.advancePC, State.setPC, State.writeReg64, State.writeReg,
      State.readReg64, RegFile.read, RegFile.write, addr, BitVec.add_assoc]
  refine fetchedAt ⟨49, by decide⟩ image running rfl
    (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 488)) (by decide +kernel)
    (by simp [c, b, observe, Quic.PTOPeriod.ARM64.observe, probeFlightAddress, State.setPC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]) ?_ (.done _)
  have word := Quic.Rd8.ARM64.wordLoad base c 9 22 488 readable
  change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
  rw [word]
  simp [c, b, probeFlightAddress, State.advancePC, State.setPC, State.writeReg64, State.writeReg,
    State.readReg64, RegFile.read, RegFile.write, addr, BitVec.add_assoc]

private theorem joinTrace {p : Program} {s u t : State} {first last : List Event}
    (left : Retired p s first u) (right : Retired p u last t) :
    Retired p s (first ++ last) t := by
  induction left with
  | done => exact right
  | next running fetch stable _ ih => exact .next running fetch stable (ih right)

theorem eligibility_equal : EligibilityExpected := by
  intro base s image running pc aligned slot flightRead flagsRead
  let a := probeSpaceAddress s
  let flight := s.mem.read64 (probeFlightAddress s)
  let flags := s.mem.read64 (probeFlagsAddress s)
  let u := (((s.writeReg64 .x0 a).writeReg64 (.gpr 22) a).writeReg64 (.gpr 9) flight)
    |>.setPC (addr base 50)
  let v := u.setPC (addr base 51)
  let w := (v.setPState (compareFlags (ptr s 20) 2)).setPC (addr base 52)
  let x := w.setPC (addr base 53)
  let y := (x.writeReg64 (.gpr 9) flags).setPC (addr base 54)
  let z := (y.setPState (maskFlags flags y.pstate)).setPC (addr base 55)
  have startTraceProof : Retired (program base) s
      [(addr base 46, [(s.sp+56, 8)], []), (addr base 47, [], []), (addr base 48, [], []),
        (addr base 49, [(probeFlightAddress s, 8)], [])] u :=
    eligibility_prefix base s image running pc aligned slot flightRead
  have launch (q : State) (qpc : q.pc = addr base 56) (qi : HasImage base q.mem)
      (alive : q.status = .Running) :
      Retired (program base) q [(addr base 56, [], []), (addr base 57, [], [])]
        (((q.writeReg64 .x0 (ptr q 19)).writeReg64 .x1 (ptr q 20)).setPC (addr base 58)) := by
    let q43 := (q.writeReg64 .x0 (ptr q 19)).setPC (addr base 57)
    refine fetchedAt ⟨56, by decide⟩ qi alive qpc
      (i := .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0) (by decide +kernel)
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, qpc]) (t := q43) ?_ ?_
    · have step := moveWord base q 0 19
      change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) q = q43
      rw [step]
      simp [q43, State.advancePC, State.setPC, State.writeReg64, State.writeReg,
        qpc, addr, BitVec.add_assoc]
    refine fetchedAt ⟨57, by decide⟩ qi alive rfl
      (i := .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0) (by decide +kernel)
      rfl ?_ (.done _)
    have step := moveWord base q43 1 20
    change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) q43 = _
    rw [step]
    simp [q43, ptr, State.advancePC, State.setPC, State.writeReg64, State.writeReg,
      State.readReg64, RegFile.read, RegFile.write, addr, BitVec.add_assoc]
  have flightCheck {trail final q}
      (qp : q = u.setPC (addr base (if flight = 0#64 then 74 else 51)))
      (after : Retired (program base) q trail final) :
      Retired (program base) u ((addr base 50, [], []) :: trail) final := by
    refine fetchedAt ⟨50, by decide⟩ image running rfl
      (i := .cbz .W64 false (.gpr 9) 96) (by decide +kernel) rfl (t := q) (stable := by rw [qp]; exact passivePC _ _) ?_ after
    have value : u.readReg64 (.gpr 9) = flight := rfl
    simp only [Program.evalInst, execInstWithSvc, State.readReg, value]
    by_cases h : flight = 0#64 <;>
      simp [h, qp, u, State.advancePC, State.setPC, State.writeReg64, State.writeReg, addr,
        BitVec.add_assoc]
  by_cases idle : flight = 0#64
  · let t := u.setPC (addr base 74)
    have reject : ¬probeEligible s := fun h => h.1 idle
    refine ⟨t, ?_, ?_, running, rfl, rfl, rfl, ?_, fun h => False.elim (reject h)⟩
    · have empty : s.mem.read64 (probeFlightAddress s) = 0#64 := idle
      rw [eligibilityTrace, if_pos empty, List.append_nil]
      exact joinTrace startTraceProof (flightCheck (q := t) (by rw [if_pos idle]) (.done _))
    · rw [if_neg reject]
      rfl
    · intro reg ne0 _ ne9 ne22
      simp [t, u, ptr, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, ne0, ne9, ne22]
  have primed {trail final} (rest : Retired (program base) w trail final) :
      Retired (program base) s
        ([(addr base 46, [(s.sp+56, 8)], []), (addr base 47, [], []), (addr base 48, [], []),
          (addr base 49, [(probeFlightAddress s, 8)], []), (addr base 50, [], []),
          (addr base 51, [], [])] ++ trail) final := by
    apply joinTrace startTraceProof
    refine flightCheck (q := v) (by simp [v, idle]) ?_
    refine fetchedAt ⟨51, by decide⟩ image running rfl
      (i := .addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false) (by decide +kernel)
      rfl (t := w) ?_ rest
    simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, u, v, w, addr, ptr,
      State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg,
      State.readReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  have applicationCheck {trail final q}
      (qp : q = w.setPC (addr base (if ptr s 20 = 2#64 then 53 else 56)))
      (rest : Retired (program base) q trail final) :
      Retired (program base) w ((addr base 52, [], []) :: trail) final := by
    refine fetchedAt ⟨52, by decide⟩ image running rfl (i := .bCond .NE 16)
      (by decide +kernel) rfl (t := q) (stable := by rw [qp]; exact passivePC _ _) ?_ rest
    have zero : w.pstate.z = decide (ptr s 20 = 2#64) := cmpZero _ _
    simp only [Program.evalInst, execInstWithSvc, ConditionHolds, zero]
    by_cases app : ptr s 20 = 2#64
    · rw [qp, if_pos app]
      simp only [decide_eq_true app, Bool.not_true, Bool.false_eq_true, if_false]
      simp [w, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
    · rw [qp, if_neg app]
      simp only [decide_eq_false app, Bool.not_false, if_true]
      simp [w, State.setPC, State.setPState, addr, BitVec.add_assoc]
  have busy : s.mem.read64 (probeFlightAddress s) ≠ 0#64 := idle
  by_cases app : ptr s 20 = 2#64
  · have confirmedRead := flagsRead idle app
    have loaded {trail final} (rest : Retired (program base) z trail final) :
        Retired (program base) w
          ([(addr base 52, [], []), (addr base 53, [(probeFlagsAddress s, 8)], []),
            (addr base 54, [], [])] ++ trail) final := by
      refine applicationCheck (q := x) (by rw [if_pos app]) ?_
      refine fetchedAt ⟨53, by decide⟩ image running rfl
        (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72)) (by decide +kernel)
        rfl (t := y) ?_ ?_
      · have word := Quic.Rd8.ARM64.wordLoad base x 9 19 72 confirmedRead
        change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
        rw [word]
        simp [x, w, v, u, y, flags, ptr, probeFlagsAddress, State.advancePC, State.setPC,
          State.setPState, State.writeReg64, State.writeReg, State.readReg64,
          RegFile.read, RegFile.write, addr, BitVec.add_assoc]
      refine fetchedAt ⟨54, by decide⟩ image running rfl
        (i := .logicalImm .W64 .ANDS .xzr (.gpr 9) 8) (by decide +kernel) rfl (t := z) ?_ rest
      simp [Program.evalInst, execInstWithSvc, execLogicalImm, maskFlags,
        State.readReg, State.readReg64, RegFile.read, RegFile.write,
        State.writeReg, State.writeReg64, evalLogical, y, z, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
    by_cases confirm : flags &&& 8#64 = 0#64
    · have reject : ¬probeEligible s := fun h => h.2 app confirm
      let t := z.setPC (addr base 74)
      refine ⟨t, ?_, ?_, running, rfl, rfl, rfl, ?_, fun h => False.elim (reject h)⟩
      · rw [eligibilityTrace, if_neg busy, if_pos app, if_neg reject, List.append_nil]
        refine primed (loaded ?_)
        refine fetchedAt ⟨55, by decide⟩ image running rfl (i := .bCond .EQ 76)
          (by decide +kernel) rfl ?_ (.done _)
        have bit : z.pstate.z = true := (maskZero flags y.pstate).trans (decide_eq_true confirm)
        simp only [Program.evalInst, execInstWithSvc, ConditionHolds, bit, if_true]
        simp [z, t, State.setPC, State.setPState, addr, BitVec.add_assoc]
      · rw [if_neg reject]
        rfl
      · intro reg ne0 _ ne9 ne22
        simp [t, z, y, x, w, v, u, ptr, State.setPC, State.setPState, State.writeReg64,
          State.readReg64, RegFile.read, RegFile.write, ne0, ne9, ne22]
    · have accept : probeEligible s := ⟨idle, fun _ => confirm⟩
      let q := z.setPC (addr base 56)
      let t := ((q.writeReg64 .x0 (ptr q 19)).writeReg64 .x1 (ptr q 20)).setPC (addr base 58)
      refine ⟨t, ?_, ?_, running, rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
      · rw [eligibilityTrace, if_neg busy, if_pos app, if_pos accept]
        refine primed (loaded ?_)
        refine fetchedAt ⟨55, by decide⟩ image running rfl (i := .bCond .EQ 76)
          (by decide +kernel) rfl (t := q) ?_ (launch q rfl image running)
        have bit : z.pstate.z = false := (maskZero flags y.pstate).trans (decide_eq_false confirm)
        simp only [Program.evalInst, execInstWithSvc, ConditionHolds, bit, Bool.false_eq_true, if_false]
        simp [z, q, State.setPC, State.setPState, State.advancePC, addr, BitVec.add_assoc]
      · rw [if_pos accept]
        rfl
      · intro reg ne0 ne1 ne9 ne22
        simp [t, q, z, y, x, w, v, u, ptr, State.setPC, State.setPState, State.writeReg64,
          State.readReg64, RegFile.read, RegFile.write, ne0, ne1, ne9, ne22]
  · have accept : probeEligible s := ⟨idle, fun h => False.elim (app h)⟩
    let q := w.setPC (addr base 56)
    let t := ((q.writeReg64 .x0 (ptr q 19)).writeReg64 .x1 (ptr q 20)).setPC (addr base 58)
    refine ⟨t, ?_, ?_, running, rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
    · rw [eligibilityTrace, if_neg busy, if_neg app, if_pos accept, List.append_nil]
      exact primed (applicationCheck (q := q) (by rw [if_neg app]) (launch q rfl image running))
    · rw [if_pos accept]
      rfl
    · intro reg ne0 ne1 ne9 ne22
      simp [t, q, w, v, u, ptr, State.setPC, State.setPState, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, ne0, ne1, ne9, ne22]

end Quic.SetLossTimer.RFC9002.ARM64
