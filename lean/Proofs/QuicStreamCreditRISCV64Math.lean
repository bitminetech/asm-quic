import Proofs.QuicStreamCreditRISCV64Guard

noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

inductive Side where | stream | connection

def Side.math : Side → Nat
  | .stream => 38
  | .connection => 92

def Side.skip : Side → Nat
  | .stream => 76
  | .connection => 132

def Side.thresholdJump : Side → BitVec 13
  | .stream => 30
  | .connection => 32

def Side.limitJump : Side → BitVec 13
  | .stream => 18
  | .connection => 20

def Raises (w : Word) (c : Credit) : Prop := threshold w c ∧ c.advertised < candidate w c

instance (w : Word) (c : Credit) : Decidable (Raises w c) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Side.mathDest (side : Side) (w : Word) (c : Credit) : Nat :=
  if Raises w c then side.math + 24 else side.skip

def Side.mathTrace (side : Side) (b : Baseline.Address) (w : Word) (c : Credit) : List Access :=
  let i := side.math
  [plain b i 4, plain b (i+4) 4, plain b (i+8) 4] ++
    if threshold w c then
      [plain b (i+12) 2, plain b (i+14) 4] ++
        (if c.consumed + w ≤ maxWord then [] else [plain b (i+18) 2]) ++
        [plain b (i+20) 4]
    else []

theorem less_remain (w : Word) (c : Credit) :
    (w >>> 1).toNat < (c.advertised-c.consumed).toNat ↔ ¬ threshold w c := by
  simp only [threshold, BitVec.le_def]
  omega

structure MathAfter (l : Load .linuxRV) (s : Guest) (start t : RAMMachine)
    (side : Side) (w : Word) (c : Credit) : Prop where
  path : Executes (side.mathTrace l.actualEntry w c) start t
  frame : Frame s t
  pc : t.regs.get? .PC = some (address l.actualEntry (side.mathDest w c))
  cap : t.regs.get? .x13 = some maxWord
  flags : t.regs.get? .x5 = start.regs.get? .x5
  biased : t.regs.get? .x17 = start.regs.get? .x17
  config : t.regs.get? .x10 = start.regs.get? .x10
  value : threshold w c → t.regs.get? .x7 = some (candidate w c)
  memory : t.mem = start.mem

theorem mathBlock {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (side : Side)
    {m : RAMMachine} (fm : Frame s m)
    (pc : m.regs.get? .PC = some (address l.actualEntry side.math))
    (w : Word) (c : Credit) (width : m.regs.get? .x6 = some w)
    (consumed : m.regs.get? .x7 = some c.consumed) (advert : m.regs.get? .x14 = some c.advertised)
    (cap : m.regs.get? .x13 = some maxWord) :
    ∃ t, MathAfter l s m t side w c := by
  let i := side.math
  let remain := c.advertised - c.consumed
  let half := w >>> (1 : Nat)
  let q1 := update l.actualEntry m i 4 .x15 remain
  have first : Executes [plain l.actualEntry i 4] m q1 := by
    apply step_value e fm i 4 (by cases side <;> decide) (by cases side <;> decide) pc (.RTYPE (r 7,r 14,r 15,.SUB))
      (by cases side <;> rfl) .x15 remain (by decide)
    · have rd : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
      simp [observed, run_map, rd, plain]
    · have left := read14 (read_staged (b := l.actualEntry) (i := i) (n := 4) advert (by decide))
      have right := read7 (read_staged (b := l.actualEntry) (i := i) (n := 4) consumed (by decide))
      simp only [scalar, execute_RTYPE, run_bind, left, right, run_pure, RETIRE_SUCCESS]
      rfl
  have f1 : Frame s q1 := by credit_frame
  let q2 := update l.actualEntry q1 (i+4) 4 .x16 half
  have p1 : q1.regs.get? .PC = some (address l.actualEntry (i+4)) := by credit_regs
  have second : Executes [plain l.actualEntry (i+4) 4] q1 q2 := by
    apply step_value e f1 (i+4) 4 (by cases side <;> decide) (by cases side <;> decide) p1 (.SHIFTIOP (1,r 6,r 16,.SRLI))
      (by cases side <;> rfl) .x16 half (by decide)
    · have rd : (get_arch_pc ()).run q1 = .ok (address l.actualEntry (i+4)) q1 := run_read _ _ _ p1
      simp [observed, run_map, rd, plain]
    · have h := read6 (read_staged (b := l.actualEntry) (i := i+4) (n := 4)
        (show q1.regs.get? .x6 = some w by credit_regs) (by decide))
      simp only [scalar, execute_SHIFTIOP, run_bind, h, run_pure, RETIRE_SUCCESS]
      rfl
  have f2 : Frame s q2 := by credit_frame
  let q3 := jump l.actualEntry q2 (if threshold w c then i+12 else side.skip)
  have third : Executes [plain l.actualEntry (i+8) 4] q2 q3 := by
    have left := read16 (read_staged (b := l.actualEntry) (i := i+8) (n := 4)
      (show q2.regs.get? .x16 = some half by credit_regs) (by decide))
    have right := read15 (read_staged (b := l.actualEntry) (i := i+8) (n := 4)
      (show q2.regs.get? .x15 = some remain by credit_regs) (by decide))
    have run := branchStep e f2 (i+8) side.skip (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
      (by credit_regs) side.thresholdJump
      (by cases side <;> first | exact address_add _ 46 30 | exact address_add _ 100 32)
      .BLTU (by simp) (r 16) (r 15) _ _ (by cases side <;> rfl) left right
    have hcmp : half.toNat < remain.toNat ↔ ¬ threshold w c := less_remain w c
    by_cases h : threshold w c
    · simpa only [q3, branchCond, hcmp, h, not_true, decide_false, Bool.false_eq_true,
        if_false, if_true, Nat.add_assoc] using run
    · simpa only [q3, branchCond, hcmp, h, not_false_eq_true, decide_true, if_true, if_false] using run
  have f3 : Frame s q3 := f2.jump _ _
  have front := append first (append second third)
  by_cases h : threshold w c
  · let q4 := update l.actualEntry q3 (i+12) 2 .x7 (c.consumed+w)
    have p3 : q3.regs.get? .PC = some (address l.actualEntry (i+12)) := by simp only [q3, if_pos h]; credit_regs
    have addWalk : Executes [plain l.actualEntry (i+12) 2] q3 q4 := by
      apply step_value e f3 (i+12) 2 (by cases side <;> decide) (by cases side <;> decide) p3 (.RTYPE (r 6,r 7,r 7,.ADD))
        (by cases side <;> rfl) .x7 (c.consumed+w) (by decide)
      · have rd : (get_arch_pc ()).run q3 = .ok (address l.actualEntry (i+12)) q3 := run_read _ _ _ p3
        simp [observed, run_map, rd, plain]
      · have lhs := read7 (read_staged (b := l.actualEntry) (i := i+12) (n := 2)
          (show q3.regs.get? .x7 = some c.consumed by credit_regs) (by decide))
        have rhs := read6 (read_staged (b := l.actualEntry) (i := i+12) (n := 2)
          (show q3.regs.get? .x6 = some w by credit_regs) (by decide))
        simp only [scalar, execute_RTYPE, run_bind, lhs, rhs, run_pure, RETIRE_SUCCESS]
        rfl
    have f4 : Frame s q4 := by credit_frame
    let q5 := jump l.actualEntry q4 (if c.consumed+w ≤ maxWord then i+20 else i+18)
    have clamp : Executes [plain l.actualEntry (i+14) 4] q4 q5 := by
      have lhs := read13 (read_staged (b := l.actualEntry) (i := i+14) (n := 4)
        (show q4.regs.get? .x13 = some maxWord by credit_regs) (by decide))
      have rhs := read7 (read_staged (b := l.actualEntry) (i := i+14) (n := 4)
        (show q4.regs.get? .x7 = some (c.consumed+w) by credit_regs) (by decide))
      have run := branchStep e f4 (i+14) (i+20) (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
        (by credit_regs) 6
        (by cases side <;> first | exact address_add _ 52 6 | exact address_add _ 106 6)
        .BGEU (by simp) (r 13) (r 7) _ _ (by cases side <;> rfl) lhs rhs
      simpa only [q5, branchCond, BitVec.le_def, decide_eq_true_eq, Nat.add_assoc] using run
    have f5 : Frame s q5 := f4.jump _ _
    have finishTail {v : RAMMachine} (fv : Frame s v)
        (pp : v.regs.get? .PC = some (address l.actualEntry (i+20)))
        (val : v.regs.get? .x7 = some (candidate w c))
        (lim : v.regs.get? .x14 = some c.advertised) :
        Executes [plain l.actualEntry (i+20) 4] v (jump l.actualEntry v (side.mathDest w c)) := by
      have lhs := read14 (read_staged (b := l.actualEntry) (i := i+20) (n := 4) lim (by decide))
      have rhs := read7 (read_staged (b := l.actualEntry) (i := i+20) (n := 4) val (by decide))
      have run := branchStep e fv (i+20) side.skip (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide) pp
        side.limitJump (by cases side <;> first | exact address_add _ 58 18 | exact address_add _ 112 20)
        .BGEU (by simp) (r 14) (r 7) _ _ (by cases side <;> rfl) lhs rhs
      have cmp : (candidate w c).toNat ≤ c.advertised.toNat ↔ ¬ c.advertised < candidate w c := by
        simp only [BitVec.lt_def]; omega
      by_cases hl : c.advertised < candidate w c <;>
        simpa only [Side.mathDest, Raises, h, true_and, hl, if_pos, if_neg, branchCond, cmp,
          not_true, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, Nat.add_assoc] using run
    by_cases hs : c.consumed+w ≤ maxWord
    · let t := jump l.actualEntry q5 (side.mathDest w c)
      have pc5 : q5.regs.get? .PC = some (address l.actualEntry (i+20)) := by
        simp only [q5, hs, if_true]; credit_regs
      have val5 : q5.regs.get? .x7 = some (candidate w c) := by
        rw [show candidate w c = c.consumed+w from if_pos hs]
        credit_regs
      have tail := finishTail f5 pc5 val5 (by credit_regs)
      refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simpa only [Side.mathTrace, i, if_pos h, if_pos hs, List.append_assoc, List.cons_append,
          List.nil_append] using append front (append addWalk (append clamp tail))
      · exact f5.jump _ _
      · credit_regs
      · credit_regs
      · credit_regs
      · credit_regs
      · credit_regs
      · intro _
        rw [show candidate w c = c.consumed+w from if_pos hs]
        credit_regs
    · let q6 := update l.actualEntry q5 (i+18) 2 .x7 maxWord
      have pc5 : q5.regs.get? .PC = some (address l.actualEntry (i+18)) := by
        simp only [q5, hs, if_false]; credit_regs
      have mv : Executes [plain l.actualEntry (i+18) 2] q5 q6 := by
        apply step_value e f5 (i+18) 2 (by cases side <;> decide) (by cases side <;> decide) pc5 (.RTYPE (r 13,r 0,r 7,.ADD))
          (by cases side <;> rfl) .x7 maxWord (by decide)
        · have rd : (get_arch_pc ()).run q5 = .ok (address l.actualEntry (i+18)) q5 := run_read _ _ _ pc5
          simp [observed, run_map, rd, plain]
        · have rhs := read13 (read_staged (b := l.actualEntry) (i := i+18) (n := 2)
            (show q5.regs.get? .x13 = some maxWord by credit_regs) (by decide))
          simp only [scalar, execute_RTYPE, run_bind, read0, rhs, run_pure, RETIRE_SUCCESS]
          rfl
      have f6 : Frame s q6 := by credit_frame
      let t := jump l.actualEntry q6 (side.mathDest w c)
      have val6 : q6.regs.get? .x7 = some (candidate w c) := by
        rw [show candidate w c = maxWord from if_neg hs]
        credit_regs
      have tail := finishTail f6 (by credit_regs)
        val6 (by credit_regs)
      refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simpa only [Side.mathTrace, i, if_pos h, if_neg hs, List.append_assoc, List.cons_append,
          List.nil_append] using append front (append addWalk (append clamp (append mv tail)))
      · exact f6.jump _ _
      · credit_regs
      · credit_regs
      · credit_regs
      · credit_regs
      · credit_regs
      · intro _
        rw [show candidate w c = maxWord from if_neg hs]
        credit_regs
  · refine ⟨q3, ?_, f3, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simpa only [Side.mathTrace, i, if_neg h, List.append_nil] using front
    · simp only [q3, Side.mathDest, Raises, h, false_and, if_false]; credit_regs
    · credit_regs
    · credit_regs
    · credit_regs
    · credit_regs
    · intro hh; exact False.elim (h hh)

end Quic.StreamCredit.RISCV64
