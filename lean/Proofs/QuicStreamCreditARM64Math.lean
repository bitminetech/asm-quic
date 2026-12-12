import Proofs.QuicStreamCreditARM64Guard

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline

set_option linter.unusedSimpArgs false

inductive Side where | stream | connection

def Side.math : Side → Nat
  | .stream => 10
  | .connection => 24

def Side.skip : Side → Nat
  | .stream => 21
  | .connection => 36

def Side.thresholdJump : Side → Word
  | .stream => 36
  | .connection => 40

def Side.limitJump : Side → Word
  | .stream => 16
  | .connection => 20

def Side.mathTrace (side : Side) (base : Address) (w : Word) (c : Credit) : List Access :=
  [plain base side.math, plain base (side.math + 1), plain base (side.math + 2)] ++
    if threshold w c then
      [plain base (side.math + 3), plain base (side.math + 4), plain base (side.math + 5),
        plain base (side.math + 6), plain base (side.math + 7)]
    else []

def Side.mathDest (side : Side) (w : Word) (c : Credit) : Nat :=
  if threshold w c ∧ c.advertised < candidate w c then side.math + 8 else side.skip

theorem preserved_trans {s t u : Machine} (st : preserved s t) (tu : preserved t u) :
    preserved s u := by
  refine ⟨fun i h0 h9 h10 h11 h12 h13 h15 =>
    (tu.1 i h0 h9 h10 h11 h12 h13 h15).trans (st.1 i h0 h9 h10 h11 h12 h13 h15), ?_⟩
  rw [← st.2, ← tu.2]

theorem mathBlock (side : Side) (base stop : Address) (s : Machine)
    (ready : Ready base stop s) (start : s.pc = site base side.math)
    (w : Word) (c : Credit)
    (windowReg : s.readReg64 (.gpr 10) = w) (doneReg : s.readReg64 (.gpr 11) = c.consumed)
    (maxReg : s.readReg64 (.gpr 12) = c.advertised) (capReg : s.readReg64 (.gpr 15) = maxWord) :
    ∃ t, Walk base stop (side.mathTrace base w c) s t ∧
      t.pc = site base (side.mathDest w c) ∧ t.status = .Running ∧
      t.mem = s.mem ∧ buffers t = buffers s ∧ t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧ t.readReg64 (.gpr 15) = maxWord ∧
      (threshold w c → t.readReg64 (.gpr 11) = candidate w c) ∧ preserved s t := by
  let i := side.math
  let remain := c.advertised - c.consumed
  let half := w >>> 1
  let sum := c.consumed + w
  let q1 := (s.writeReg64 (.gpr 13) remain).setPC (site base (i+1))
  let q2 := (q1.setPState (compareFlags remain half)).setPC (site base (i+2))
  have w0 : Walk base stop [plain base i] s q1 := by
    apply atStep ready (by cases side <;> decide) start
    · cases side <;> simp [i, Side.math, observation, instructions, plain, start]
    · have eq : eval (program base) i s =
          (program base).evalInst (.addSubShift .W64 .SUB (.gpr 13) (.gpr 12) (.gpr 11) .LSL 0) s :=
        by cases side <;> rfl
      rw [eq, sub, maxReg, doneReg]
      exact advance base i _ start
  have w1 : Walk base stop [plain base (i+1)] q1 q2 := by
    apply atStep (show Ready base stop q1 from ⟨ready.loaded, ready.live, ready.apart⟩)
      (by cases side <;> decide) rfl
    · cases side <;> rfl
    · have eq : eval (program base) (i+1) q1 =
          (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 10) .LSR 1) q1 :=
        by cases side <;> rfl
      rw [eq, lsrCompare]
      have remainReg : q1.readReg64 (.gpr 13) = remain := rfl
      have halfReg : q1.readReg64 (.gpr 10) = w := windowReg
      rw [remainReg, halfReg]
      exact advance base (i+1) _ rfl
  have branch2 : eval (program base) (i+2) q2 =
      (if ConditionHolds .HI (compareFlags remain half)
        then q2.setPC (q2.pc + side.thresholdJump) else q2.advancePC) := by cases side <;> rfl
  have notThreshold : half < remain ↔ ¬ threshold w c := by
    unfold threshold
    simp only [half, remain, BitVec.le_def, BitVec.lt_def]
    omega
  by_cases h : threshold w c
  · let q3 := q2.setPC (site base (i+3))
    have w2 : Walk base stop [plain base (i+2)] q2 q3 := by
      apply atStep (show Ready base stop q2 from ⟨ready.loaded, ready.live, ready.apart⟩)
        (by cases side <;> decide) rfl
      · cases side <;> rfl
      · rw [branch2, compareHI]
        simp only [notThreshold, h, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
        exact advance base (i+2) _ rfl
    let q4 := (q3.writeReg64 (.gpr 11) sum).setPC (site base (i+4))
    have w3 : Walk base stop [plain base (i+3)] q3 q4 := by
      apply atStep (show Ready base stop q3 from ⟨ready.loaded, ready.live, ready.apart⟩)
        (by cases side <;> decide) rfl
      · cases side <;> rfl
      · have eq : eval (program base) (i+3) q3 =
            (program base).evalInst (.addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 10) .LSL 0) q3 :=
          by cases side <;> rfl
        rw [eq, add, show q3.readReg64 (.gpr 11) = c.consumed from doneReg, show q3.readReg64 (.gpr 10) = w from windowReg]
        exact advance base (i+3) _ rfl
    let q5 := (q4.setPState (compareFlags sum maxWord)).setPC (site base (i+5))
    have w4 : Walk base stop [plain base (i+4)] q4 q5 := by
      apply atStep (show Ready base stop q4 from ⟨ready.loaded, ready.live, ready.apart⟩)
        (by cases side <;> decide) rfl
      · cases side <;> rfl
      · have eq : eval (program base) (i+4) q4 =
            (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 15) .LSL 0) q4 :=
          by cases side <;> rfl
        rw [eq, cmp, show q4.readReg64 (.gpr 11) = sum from rfl, show q4.readReg64 (.gpr 15) = maxWord from capReg]
        exact advance base (i+4) _ rfl
    let proposed := candidate w c
    let q6 := (q5.writeReg64 (.gpr 11) proposed).setPC (site base (i+6))
    have w5 : Walk base stop [plain base (i+5)] q5 q6 := by
      apply atStep (show Ready base stop q5 from ⟨ready.loaded, ready.live, ready.apart⟩)
        (by cases side <;> decide) rfl
      · cases side <;> rfl
      · have eq : eval (program base) (i+5) q5 =
            (program base).evalInst (.condSelect .W64 .CSEL (.gpr 11) (.gpr 11) (.gpr 15) .LS) q5 :=
          by cases side <;> rfl
        rw [eq, selectLS, show q5.pstate = compareFlags sum maxWord from rfl, compareLS]
        rw [show q5.readReg64 (.gpr 11) = sum from rfl, show q5.readReg64 (.gpr 15) = maxWord from capReg]
        have branch : (if decide (sum ≤ maxWord) then sum else maxWord) = proposed := by simp [proposed, candidate, sum]
        rw [branch]
        exact advance base (i+5) _ rfl
    let q7 := (q6.setPState (compareFlags proposed c.advertised)).setPC (site base (i+7))
    have w6 : Walk base stop [plain base (i+6)] q6 q7 := by
      apply atStep (show Ready base stop q6 from ⟨ready.loaded, ready.live, ready.apart⟩)
        (by cases side <;> decide) rfl
      · cases side <;> rfl
      · have eq : eval (program base) (i+6) q6 =
            (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0) q6 :=
          by cases side <;> rfl
        rw [eq, cmp, show q6.readReg64 (.gpr 11) = proposed from rfl, show q6.readReg64 (.gpr 12) = c.advertised from maxReg]
        exact advance base (i+6) _ rfl
    let t := q7.setPC (site base (side.mathDest w c))
    have w7 : Walk base stop [plain base (i+7)] q7 t := by
      apply atStep (show Ready base stop q7 from ⟨ready.loaded, ready.live, ready.apart⟩)
        (by cases side <;> decide) rfl
      · cases side <;> rfl
      · have eq : eval (program base) (i+7) q7 =
            (if ConditionHolds .LS (compareFlags proposed c.advertised)
              then q7.setPC (q7.pc + side.limitJump) else q7.advancePC) := by cases side <;> rfl
        rw [eq, compareLS]
        have opposite : proposed ≤ c.advertised ↔ ¬ c.advertised < proposed := by
          simp only [BitVec.le_def, BitVec.lt_def]
          omega
        by_cases increase : c.advertised < proposed
        · simpa only [opposite, increase, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, t,
            Side.mathDest, h, true_and, if_pos, proposed] using advance base (i+7) q7 rfl
        · simp only [opposite, increase, not_false_eq_true, decide_true, if_true]
          have dest : side.mathDest w c = side.skip := by simp [Side.mathDest, h, ← show proposed = candidate w c from rfl, increase]
          rw [show t = q7.setPC (site base side.skip) from congrArg (fun j => q7.setPC (site base j)) dest]
          exact movePCTarget base (i+7) side.skip _ rfl side.limitJump (by cases side <;> decide)
    refine ⟨t, ?_, rfl, ready.live, rfl, rfl, rfl, capReg, fun _ => rfl, ?_⟩
    · simpa only [Side.mathTrace, if_pos h, i] using
        (((w0.append w1).append w2).append ((w3.append w4).append ((w5.append w6).append w7)))
    · refine ⟨?_, rfl⟩
      intro r h0 h9 h10 h11 h12 h13 h15
      change r ≠ 11#5 at h11
      change r ≠ 13#5 at h13
      simp [t, q7, q6, q5, q4, q3, q2, q1, State.setPC, State.setPState,
        State.writeReg64, RegFile.write, RegFile.read, h11, h13]
  · let t := q2.setPC (site base (side.mathDest w c))
    have w2 : Walk base stop [plain base (i+2)] q2 t := by
      apply atStep (show Ready base stop q2 from ⟨ready.loaded, ready.live, ready.apart⟩)
        (by cases side <;> decide) rfl
      · cases side <;> rfl
      · rw [branch2, compareHI]
        simp only [notThreshold, h, not_false_eq_true, decide_true, if_true]
        have dest : side.mathDest w c = side.skip := by simp [Side.mathDest, h]
        rw [show t = q2.setPC (site base side.skip) from congrArg (fun j => q2.setPC (site base j)) dest]
        exact movePCTarget base (i+2) side.skip _ rfl side.thresholdJump (by cases side <;> decide)
    refine ⟨t, ?_, rfl, ready.live, rfl, rfl, rfl, capReg, fun yes => (h yes).elim, ?_⟩
    · simpa only [Side.mathTrace, if_neg h, i] using (w0.append w1).append w2
    · refine ⟨?_, rfl⟩
      intro r h0 h9 h10 h11 h12 h13 h15
      change r ≠ 13#5 at h13
      simp [t, q2, q1, State.setPC, State.setPState, State.writeReg64,
        RegFile.write, RegFile.read, h13]

end Quic.StreamCredit.ARM64
