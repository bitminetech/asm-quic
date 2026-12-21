import Proofs.QuicOnAckRISCV64GrowthStop


noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
open Quic.CCAcked (TraceEvent relativeAddress)
open Quic.CCAckedRFC.RISCV64 (expectedTrace bodyBase Fetched )

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000


inductive GrowthSteps : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s) : GrowthSteps s [] s
  | next {s t u : RAMMachine} {e : TraceEvent} {es : List TraceEvent}
      (pc : s.regs.get? .PC = some e.1)
      (step : (retireFetched CCAcked.RISCV64.executeSite).run s = .ok true t)
      (tail : GrowthSteps t es u) : GrowthSteps s (e::es) u

theorem observedGate {b : Baseline.Address} {s : RAMMachine} {e : TraceEvent}
    (obs : CCAckedRFC.RISCV64.observeGate b s = some e) : s.regs.get? .PC = some e.1 := by
  unfold CCAckedRFC.RISCV64.observeGate at obs
  cases h : s.regs.get? .PC <;> simp [h] at obs
  split at obs <;> cases h13 : s.regs.get? .x13 <;> simp [h13] at obs <;> subst e <;> rfl

theorem observedBody {b : Baseline.Address} {s : RAMMachine} {e : TraceEvent}
    (obs : CCAcked.RISCV64.observeAt b s = some e) : s.regs.get? .PC = some e.1 := by
  unfold CCAcked.RISCV64.observeAt at obs
  cases h : s.regs.get? .PC <;> simp [h] at obs
  split at obs
  · cases r : s.regs.get? .x11 <;> simp [r] at obs <;> subst e <;> rfl
  · cases r : s.regs.get? .x10 <;> simp [r] at obs <;> subst e <;> rfl
  · cases r : s.regs.get? .x12 <;> simp [r] at obs <;> subst e <;> rfl
  · cases r : s.regs.get? .x10 <;> simp [r] at obs <;> subst e <;> rfl
  · cases r : s.regs.get? .x10 <;> simp [r] at obs <;> subst e <;> rfl
  · cases r : s.regs.get? .x10 <;> simp [r] at obs <;> subst e <;> rfl
  · cases Option.some.inj obs;rfl

theorem growthSteps {b : Baseline.Address} {s t : RAMMachine} {es : List TraceEvent}
    (h : Fetched b s es t) : GrowthSteps s es t := by
  induction h with
  | done => exact .done _
  | next obs step _ ih => exact .next (observedGate obs) step ih
  | body pc path =>
    clear pc
    induction path with
    | done => exact .done _
    | next obs step _ ih => exact .next (observedBody obs) step ih

theorem GrowthSteps.unique {b : Baseline.Address} {s t u : RAMMachine} {es fs : List TraceEvent}
    (left : GrowthSteps s es t)
    (right : GrowthSteps s fs u)
    (end1 : EndsWith (growthReturn b) es) (end2 : EndsWith (growthReturn b) fs) : t = u := by
  induction left generalizing fs u with
  | done => exact (show False from end1).elim
  | next op step more ih =>
    cases right with
    | done => exact (show False from end2).elim
    | next other step' tail =>
      have same := Option.some.inj (op.symm.trans other)
      cases step.symm.trans step'
      rw [EndsWith] at end1 end2
      rw [← same] at end2
      split at end1
      · rename_i hit
        rw [if_pos hit] at end2
        subst_vars
        cases tail
        cases more
        rfl
      · rename_i miss
        rw [if_neg miss] at end2
        exact ih tail end1 end2


theorem growthUnique {b : Baseline.Address} {s t u : RAMMachine} {es fs : List TraceEvent}
    (left : Fetched b s es t) (right : Fetched b s fs u)
    (end1 : EndsWith (growthReturn b) es) (end2 : EndsWith (growthReturn b) fs) : t = u :=
  (growthSteps left).unique (growthSteps right) end1 end2

end Quic.OnAck.RISCV64
