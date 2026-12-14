import Expected.QuicSetLossTimerRFCRISCV64Schedule
import Proofs.QuicSetLossTimerRFCRISCV64Execution
import Proofs.QuicPTOPeriodUncappedRISCV64Equal

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)
open Quic.Space.Registered (result)

private theorem scheduledPTO (p : PeriodComputationEntry base sp conn index space clock s fallback r kind) :
    ptoSchedule base sp conn r kind (Quic.PTOPeriodUncapped.RISCV64.fullTrace p.leaf) := by
  let entered := afterCall base (periodPrepared base fallback s conn index sp p.physical)
    (periodCallIndex fallback)
  have connection : entered.regs.get? .x10 = some conn := by
    simp (disch := decide) only [entered, afterCall, periodPrepared, periodInput, periodSaved, periodIndex,
      periodConn, registerAt, setPC, stageAt, Quic.CloseTimer.RISCV64.wordRegs, read_put_other, read_put]
  have input : entered.regs.get? .x11 = some (sp + 48) := by
    simp (disch := decide) only [entered, afterCall, periodPrepared, periodInput, registerAt, setPC,
      stageAt, read_put_other, read_put]
  have output : entered.regs.get? .x12 = some (sp + 56) := by
    simp (disch := decide) only [entered, afterCall, periodPrepared, registerAt, setPC, stageAt,
      read_put_other, read_put]
  have enteredEq : p.leaf.p.entry = entered := p.entered
  rw [← enteredEq] at connection input output
  exact ⟨p.leaf, p.callee, Option.some.inj (p.leaf.conn.symm.trans connection),
    Option.some.inj (p.leaf.space.symm.trans input), Option.some.inj (p.leaf.output.symm.trans output),
    p.inputs, rfl⟩

private theorem lossScheduled {p : LossIterationEntry base sp conn index previous candidate s}
    (run : LossIterationFetched base sp conn index previous candidate s t p) :
    LinkedFetched base s (publicLossIteration base sp conn index previous candidate) t := by
  obtain ⟨ret, start, leaf, finish, _⟩ := run
  simpa only [publicLossIteration, List.append_assoc] using
    LinkedFetched.append (.append (.timer start) (.space p.load p.leaf ret leaf ⟨sp,rfl⟩)) (.timer finish)

private theorem periodScheduled {p : PeriodComputationEntry base sp conn index space clock s fallback r kind}
    (spaceValue : space = result kind.id + conn)
    (run : PeriodComputationFetched base sp conn index space clock s t fallback r kind p) :
    ∃ trace, LinkedFetched base s trace t ∧ periodSchedule base sp conn clock r kind fallback trace := by
  obtain ⟨ret, start, leaf, _, finish, _⟩ := run
  refine ⟨_, .append (.append (.timer start) (.period leaf ⟨p.leaf,p.callee,rfl⟩)) (.timer finish), _, scheduledPTO p, ?_⟩
  simp only [periodPrefix, periodSuffix, spaceValue]

private theorem probeScheduled {p : ProbeIterationEntry base sp conn clock previous s r kind}
    (run : ProbeIterationFetched base sp conn clock previous s t r kind p) :
    ∃ trace, LinkedFetched base s trace t ∧ probeSchedule base sp conn clock previous r kind trace := by
  obtain ⟨ret, read, gate, start, leaf, loaded, tested, _, branches, _⟩ := run
  have prefixRun : LinkedFetched base s (probePrefix base sp conn r kind) gate :=
    .append (.append (.append (.timer start) (.space p.load p.leaf ret leaf ⟨sp,rfl⟩)) (.timer loaded)) (.timer tested)
  rcases branches with ⟨skip, advance, _⟩ | ⟨active, computed, updated, pto, computation, select, advance, _⟩
  · exact ⟨_, .append prefixRun (.timer advance), by simp [probeSchedule, skip]⟩
  · obtain ⟨period, ran, scheduled⟩ := periodScheduled rfl computation
    refine ⟨_, .append (.append (.append prefixRun ran) (.timer select)) (.timer advance), ?_⟩
    simp only [probeSchedule, if_neg active]
    exact ⟨period, scheduled, rfl⟩

private theorem antiScheduled (run : AntiDispatchFetched base sp conn clock app previous s t i) :
    ∃ trace, LinkedFetched base s trace t ∧ antiSchedule base sp conn clock app previous i trace := by
  obtain ⟨gated, gate, _, branches, _⟩ := run
  rcases branches with ⟨skip, rfl⟩ | ⟨active, space, computed, pto, computation, finish, _⟩
  · exact ⟨_, .timer gate, by simp [antiSchedule, skip]⟩
  · obtain ⟨ret, start, leaf, _, deadline, _⟩ := computation
    have tail :
        Fetched base ret (periodSuffix base sp conn clock i.recovery .initial true) computed := by
      simpa only [periodSuffix, originTrace, if_true] using deadline
    have scheduled := scheduledPTO pto
    refine ⟨_, .append (.append (.timer gate)
      (.append (.append (.timer start) (.period leaf ⟨pto.leaf,pto.callee,rfl⟩)) (.timer tail))) (.timer finish), ?_⟩
    simp only [antiSchedule, if_pos active]
    exact ⟨_, ⟨_, scheduled, rfl⟩, rfl⟩

private theorem lossScanScheduled {p : LossScanAccess base sp conn r s}
    (run : LossScanFetched base sp conn r s t p) :
    LinkedFetched base s (publicLossScan base sp conn r) t := by
  obtain ⟨u, v, next, last, first, second, third⟩ := run
  simpa only [publicLossScan, List.append_assoc] using
    LinkedFetched.append (.append (lossScheduled first) (lossScheduled second)) (lossScheduled third)

private theorem probeScanScheduled {p : ProbeScanAccess base sp conn clock r s}
    (run : ProbeScanFetched base sp conn clock r s t p) :
    ∃ trace, LinkedFetched base s trace t ∧ probeScanSchedule base sp conn clock r trace := by
  obtain ⟨u, v, next, last, first, second, third⟩ := run
  obtain ⟨a, ra, sa⟩ := probeScheduled first
  obtain ⟨b, rb, sb⟩ := probeScheduled second
  obtain ⟨c, rc, sc⟩ := probeScheduled third
  exact ⟨_, .append (.append ra rb) rc, a, b, c, sa, sb, sc, rfl⟩

theorem dispatchScheduled {p : DispatchAccess base sp conn clock i s}
    (run : DispatchFetched base sp conn clock i s t p) :
    ∃ trace, LinkedFetched base s trace t ∧ DispatchSchedule base sp conn clock i trace := by
  obtain ⟨scanned, gated, losses, gate, _, branches, _⟩ := run
  have first := LinkedFetched.append (lossScanScheduled losses) (.timer gate)
  rcases branches with ⟨stop, rfl⟩ | ⟨go, checked, credit, _, branches⟩
  · exact ⟨_, first, by simp [DispatchSchedule, stop]⟩
  have checkedRun := LinkedFetched.append first (.timer credit)
  rcases branches with ⟨blocked, rfl⟩ | ⟨allowed, initialized, probed, pto, reset, _, probe, anti⟩
  · exact ⟨_, checkedRun, by simp [DispatchSchedule, go, blocked]⟩
  obtain ⟨a, ra, sa⟩ := probeScanScheduled probe
  obtain ⟨b, rb, sb⟩ := antiScheduled anti
  exact ⟨_, .append (.append (.append checkedRun (.timer reset)) ra) rb, by
    simp only [DispatchSchedule, if_neg go, if_neg allowed]
    exact ⟨a, b, sa, sb, rfl⟩⟩

theorem timer_scheduled_equal : TimerScheduledExpected := by
  intro base stack conn clock i s pc sp con time entry
  obtain ⟨entered, ready, t, access, exit, prefixRun, body, finish, link, _, _, status, _⟩ :=
    timer_execution_equal base stack conn clock i s pc sp con time entry
  obtain ⟨events, fetched, schedule⟩ := dispatchScheduled body
  exact ⟨t, _, .append (.append (.timer prefixRun) fetched) (.timer finish),
    ⟨events, schedule, rfl⟩, link, status⟩

private theorem ptoUnique (a : ptoSchedule base sp conn r kind x) (b : ptoSchedule base sp conn r kind y) :
    x = y := by
  obtain ⟨ca, ba, coa, spa, oa, va, rfl⟩ := a
  obtain ⟨cb, bb, cob, spb, ob, vb, rfl⟩ := b
  exact Quic.PTOPeriodUncapped.RISCV64.public_trace ca cb (va.trans vb.symm) (ba.trans bb.symm)
    (coa.trans cob.symm) (spa.trans spb.symm) (oa.trans ob.symm)

private theorem periodUnique (a : periodSchedule base sp conn clock r kind fallback x)
    (b : periodSchedule base sp conn clock r kind fallback y) : x = y := by
  obtain ⟨l, la, rfl⟩ := a
  obtain ⟨m, lb, rfl⟩ := b
  rw [ptoUnique la lb]

private theorem probeUnique (a : probeSchedule base sp conn clock prev r kind x)
    (b : probeSchedule base sp conn clock prev r kind y) : x = y := by
  unfold probeSchedule at a b
  by_cases skip : probeSkipped r kind
  · simp only [if_pos skip] at a b
    exact a.trans b.symm
  · simp only [if_neg skip] at a b
    obtain ⟨l, ha, rfl⟩ := a
    obtain ⟨m, hb, rfl⟩ := b
    rw [periodUnique ha hb]

private theorem scanUnique (a : probeScanSchedule base sp conn clock r x)
    (b : probeScanSchedule base sp conn clock r y) : x = y := by
  obtain ⟨first, second, third, fa, sa, ta, rfl⟩ := a
  obtain ⟨first', second', third', fb, sb, tb, rfl⟩ := b
  rw [probeUnique fa fb, probeUnique sa sb, probeUnique ta tb]

private theorem antiUnique (a : antiSchedule base sp conn clock app prev i x)
    (b : antiSchedule base sp conn clock app prev i y) : x = y := by
  unfold antiSchedule at a b
  by_cases fallback : needsFallback i prev
  · simp only [if_pos fallback] at a b
    obtain ⟨l, ha, rfl⟩ := a
    obtain ⟨m, hb, rfl⟩ := b
    rw [periodUnique ha hb]
  · simp only [if_neg fallback] at a b
    exact a.trans b.symm

theorem timer_public_trace : TimerPublicTraceExpected := by
  intro base sp conn clock i a b sa sb
  obtain ⟨x, xa, rfl⟩ := sa
  obtain ⟨y, yb, rfl⟩ := sb
  congr 2
  unfold DispatchSchedule at xa yb
  by_cases stops : stopsAtLoss i.recovery
  · simp only [if_pos stops] at xa yb
    exact xa.trans yb.symm
  · simp only [if_neg stops] at xa yb
    by_cases blocked : amplificationBlocked i
    · simp only [if_pos blocked] at xa yb
      exact xa.trans yb.symm
    · simp only [if_neg blocked] at xa yb
      obtain ⟨p, q, pa, qa, rfl⟩ := xa
      obtain ⟨u, v, pu, qv, rfl⟩ := yb
      rw [scanUnique pa pu, antiUnique qa qv]

end Quic.SetLossTimer.RFC9002.RISCV64
