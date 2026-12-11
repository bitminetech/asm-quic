import Expected.QuicRangeRemoveARM64Entry
import Proofs.QuicRangeRemoveARM64Iteration

namespace Quic.RangeRemove.ARM64
open Arm64

private theorem zeroFlag (a b : Word) :
    (compareFlags a b).z = decide (a.toNat = b.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h' : a - b + b = b := by rw [h, BitVec.zero_add]
    rw [BitVec.sub_add_cancel] at h'
    rw [h']
  · intro h
    rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]

private theorem countBranch (base : Word) (s : State) (n : Word)
    (flags : s.pstate = compareFlags n 12) :
    (program base).evalInst (.bCond .HI 72) s =
      if 12 < n.toNat then s.setPC (s.pc + 72) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag]
  by_cases h : 12 < n.toNat
  · have a : 12 ≤ n.toNat := by omega
    have b : n.toNat ≠ 12 := by omega
    simp [a, b, h]
  · by_cases b : 12 ≤ n.toNat
    · have same : n.toNat = 12 := by omega
      simp [same]
    · simp [b, h]

private theorem indexBranch (base : Word) (s : State) (i n : Word)
    (flags : s.pstate = compareFlags i n) :
    (program base).evalInst (.bCond .CS 64) s =
      if n.toNat ≤ i.toNat then s.setPC (s.pc + 64) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry]

private theorem successAdd (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr 3) (.gpr 0) 80 false) s =
      (s.writeReg64 (.gpr 3) (w s 0 + 80)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, w, noCarryAdd]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem entry : EntryExpected := by
  intro base s image running pc countRead indexRead
  let n := count s
  let i := index s
  let p1 := regAt s 2 n (base + 4)
  let p2 := regAt p1 1 i (base + 8)
  let p3 := (p2.setPState (compareFlags n 12)).setPC (base + 12)
  let p4 := p3.setPC (base + 16)
  let p5 := (p4.setPState (compareFlags i n)).setPC (base + 20)
  let p6 := p5.setPC (base + 24)
  let good := regAt p6 3 (w s 0 + 80) (base + 28)
  have preload {k t} (tail : CountedSteps (program base) k p3 t) :
      CountedSteps (program base) (k+3) s t := by
    refine nextAt ⟨0, by decide⟩ image running (by simp [pc]) (t := p1) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 72)) s = _
      rw [wordLoad base s 2 0 72 countRead]
      simp [p1, regAt, n, count, State.setPC, State.advancePC, State.writeReg64, pc]
    refine nextAt ⟨1, by decide⟩ image running rfl (t := p2) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) p1 = _
      have ok : p1.mem.canRead (w p1 1 + 0) 8 = true := by
        simpa [p1, w, regAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read,
          RegFile.write, BitVec.add_zero] using indexRead
      rw [wordLoad base p1 1 1 0 ok]
      simp [p1, p2, regAt, i, index, State.setPC, State.advancePC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextAt ⟨2, by decide⟩ image running rfl (t := p3) ?_ tail
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 12 false) p2 = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, p1, p2, p3, regAt,
      State.readReg, State.writeReg, State.setPState, State.advancePC, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have safe (ok : ¬ 12 < n.toNat) {k t} (tail : CountedSteps (program base) k p5 t) :
      CountedSteps (program base) (k+2) p3 t := by
    refine nextAt ⟨3, by decide⟩ image running rfl (t := p4) ?_ ?_
    · change (program base).evalInst (.bCond .HI 72) p3 = _
      rw [countBranch base p3 n rfl, if_neg ok]
      simp [p4, p3, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextAt ⟨4, by decide⟩ image running rfl (t := p5) ?_ tail
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 2) .LSL 0) p4 = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, shiftVal, shift64, p1, p2, p3, p4, p5,
      regAt, State.readReg, State.writeReg, State.setPState, State.advancePC, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have reject (h : State) (him : HasImage base h.mem) (hlive : h.status = .Running) (hpc : h.pc = base + 84) :
      CountedSteps (program base) 2 h ((regAt h 0 2 (base + 88)).setPC (w h 30)) := by
    refine nextAt ⟨21, by decide⟩ him hlive hpc (t := regAt h 0 2 (base + 88)) ?_ ?_
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) h = _
      simp [Program.evalInst, execInstWithSvc, regAt, State.advancePC, State.setPC, State.writeReg,
        State.writeReg64, BitVec.add_assoc, hpc]
    refine nextAt ⟨22, by decide⟩ him hlive rfl ?_ (.zero _)
    change (program base).evalInst (.ret (.gpr 30)) (regAt h 0 2 (base + 88)) = _
    rw [returnExec]
    simp [w, regAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  by_cases badCount : 12 < n.toNat
  · let q := p3.setPC (base + 84)
    let t := (regAt q 0 2 (base + 88)).setPC (w q 30)
    have run : CountedSteps (program base) 3 p3 t := by
      refine nextAt ⟨3, by decide⟩ image running rfl (t := q) ?_ (reject q image running rfl)
      change (program base).evalInst (.bCond .HI 72) p3 = _
      rw [countBranch base p3 n rfl, if_pos badCount]
      simp [q, p3, State.setPC, BitVec.add_assoc]
    refine ⟨t, ?_, rfl, rfl, running, ?_, ?_, ?_⟩
    · rw [if_pos badCount]
      exact preload run
    · intro r a b c _
      change r ≠ 0#5 at a
      change r ≠ 1#5 at b
      change r ≠ 2#5 at c
      simp [t, q, p3, p2, p1, regAt, State.setPC, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, a, b, c]
    · intro ok
      exact False.elim (Nat.not_lt_of_ge ok.1 badCount)
    · intro _
      simp [t, q, p3, p2, p1, w, regAt, State.setPC, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
  · by_cases badIndex : n.toNat ≤ i.toNat
    · let q := p5.setPC (base + 84)
      let t := (regAt q 0 2 (base + 88)).setPC (w q 30)
      have run : CountedSteps (program base) 3 p5 t := by
        refine nextAt ⟨5, by decide⟩ image running rfl (t := q) ?_ (reject q image running rfl)
        change (program base).evalInst (.bCond .CS 64) p5 = _
        rw [indexBranch base p5 i n rfl, if_pos badIndex]
        simp [q, p5, State.setPC, BitVec.add_assoc]
      refine ⟨t, ?_, rfl, rfl, running, ?_, ?_, ?_⟩
      · rw [if_neg badCount, if_pos badIndex]
        exact preload (safe badCount run)
      · intro r a b c _
        change r ≠ 0#5 at a
        change r ≠ 1#5 at b
        change r ≠ 2#5 at c
        simp [t, q, p5, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.writeReg64,
          RegFile.read, RegFile.write, a, b, c]
      · intro ok
        exact False.elim (Nat.not_le_of_gt ok.2 badIndex)
      · intro _
        simp [t, q, p5, p4, p3, p2, p1, w, regAt, State.setPC, State.setPState,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    · have run : CountedSteps (program base) 2 p5 good := by
        refine nextAt ⟨5, by decide⟩ image running rfl (t := p6) ?_ ?_
        · change (program base).evalInst (.bCond .CS 64) p5 = _
          rw [indexBranch base p5 i n rfl, if_neg badIndex]
          simp [p6, p5, State.advancePC, State.setPC, BitVec.add_assoc]
        refine nextAt ⟨6, by decide⟩ image running rfl (t := good) ?_ (.zero _)
        change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 3) (.gpr 0) 80 false) p6 = _
        rw [successAdd]
        simp [good, p6, p5, p4, p3, p2, p1, w, regAt, State.advancePC, State.setPC,
          State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
      refine ⟨good, ?_, rfl, rfl, running, ?_, ?_, ?_⟩
      · rw [if_neg badCount, if_neg badIndex]
        exact preload (safe badCount run)
      · intro r _ b c d
        change r ≠ 1#5 at b
        change r ≠ 2#5 at c
        change r ≠ 3#5 at d
        simp [good, p6, p5, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.writeReg64,
          RegFile.read, RegFile.write, b, c, d]
      · intro _
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp [good, p6, p5, p4, p3, p2, p1, w, regAt, State.setPC, State.setPState,
            State.readReg64, State.writeReg64, RegFile.read, RegFile.write, i, n]
      · intro denied
        exact False.elim (denied ⟨Nat.le_of_not_gt badCount, Nat.lt_of_not_ge badIndex⟩)

end Quic.RangeRemove.ARM64
