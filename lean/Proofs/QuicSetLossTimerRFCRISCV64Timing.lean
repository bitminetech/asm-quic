import Expected.QuicSetLossTimerRFCRISCV64Timing

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open Quic.PTOPeriod (Word)

private theorem leafBound (h : ptoSchedule base sp conn r kind trace) : trace.length ≤ 30 := by
  obtain ⟨c, _, _, _, _, _, rfl⟩ := h

  unfold Quic.PTOPeriodUncapped.RISCV64.fullTrace
  split
  · simp [Quic.PTOPeriodUncapped.RISCV64.expectedTrace]
  split
  · simp [Quic.PTOPeriodUncapped.RISCV64.varianceTrace]

  unfold Quic.PTOPeriodUncapped.RISCV64.remainingTrace Quic.PTOPeriodUncapped.RISCV64.floorTrace
  simp only [List.length_append]
  repeat' split
  all_goals simp [Quic.PTOPeriodUncapped.RISCV64.firstTrace, Quic.PTOPeriodUncapped.RISCV64.smoothTrace,
    Quic.PTOPeriodUncapped.RISCV64.routeTrace, Quic.PTOPeriodUncapped.RISCV64.delayTrace,
    Quic.PTOPeriodUncapped.RISCV64.countTrace, Quic.PTOPeriodUncapped.RISCV64.shiftTrace,
    Quic.PTOPeriodUncapped.RISCV64.successTrace, Quic.PTOPeriodUncapped.RISCV64.failTrace]

private theorem periodBound (h : periodSchedule base sp conn clock r kind fallback trace) :
    trace.length ≤ 46 := by
  obtain ⟨l, called, rfl⟩ := h
  have leaf := leafBound called
  have enter : (periodPrefix base sp fallback).length = 6 := by simp [periodPrefix, periodSetupTrace]
  have exit : (periodSuffix base sp conn clock r kind fallback).length ≤ 10 := by
    simp only [periodSuffix, List.length_append, periodValueTrace, originTrace, deadlineAddTrace]
    split <;> split <;> split <;> split <;> (simp <;> decide)
  simpa only [List.length_append, enter] using (show 6 + l.length +
    (periodSuffix base sp conn clock r kind fallback).length ≤ 46 by omega)

private theorem lossBound (base sp conn index prev candidate : Word) :
    (publicLossIteration base sp conn index prev candidate).length ≤ 20 := by
  simp only [publicLossIteration, lossIterationLeafTrace, Quic.Space.Registered.trace, lossSelectTrace,
    lookupSetupTrace, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd]
  split <;> (simp <;> decide)

private theorem probeBound (h : probeSchedule base sp conn clock prev r kind trace) : trace.length ≤ 73 := by
  have pre : (probePrefix base sp conn r kind).length ≤ 22 := by
    simp only [probePrefix, lookupSetupTrace, probeLookupTrace, probeReadTrace, probeGateTrace,
      Quic.Space.Registered.trace, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd]
    split
    · simp
    · split <;> (simp <;> decide)
  have later : (probeAdvanceTrace base).length = 3 := rfl
  unfold probeSchedule at h
  split at h
  · rw [h, List.length_append, later]
    omega
  · obtain ⟨period, ran, rfl⟩ := h
    have pto := periodBound ran
    have update : (probeUpdateTrace base (probeDeadline r kind (r.space kind).lastSent) prev).length ≤ 2 := by
      unfold probeUpdateTrace
      split <;> (simp <;> decide)
    simp only [List.length_append, later]
    omega

private theorem probeScanBound (h : probeScanSchedule base sp conn clock r trace) : trace.length ≤ 219 := by
  obtain ⟨a, b, c, ra, rb, rc, rfl⟩ := h
  have lenA := probeBound ra
  have lenB := probeBound rb
  have lenC := probeBound rc
  simp only [List.length_append]
  omega

private theorem antiBound (h : antiSchedule base sp conn clock app prev i trace) : trace.length ≤ 59 := by
  have start : (antiGateTrace base conn app prev i).length ≤ 12 := by
    unfold antiGateTrace antiFlightTrace antiRoleTrace antiAckTrace
    simp only [List.length_append]
    repeat' split <;> simp
  unfold antiSchedule at h
  split at h
  · obtain ⟨period, ran, rfl⟩ := h
    have bound := periodBound ran
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [h]
    omega

private theorem dispatchBound (h : DispatchSchedule base sp conn clock i trace) : trace.length ≤ 361 := by
  let r := i.recovery
  have losses : (publicLossScan base sp conn r).length ≤ 60 := by
    have a := lossBound base sp conn 0 unset (r.space .initial).lossTime
    have b := lossBound base sp conn 1 (r.space .initial).lossTime (r.space .handshake).lossTime
    have c := lossBound base sp conn 2 (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)
      (r.space .application).lossTime
    simp only [publicLossScan, List.length_append]
    omega
  have gate : (lossGateTrace base conn (lossMinimum r) r.state).length ≤ 5 := by
    unfold lossGateTrace
    split <;> simp
  have credit : (creditTrace base conn i).length ≤ 17 := by
    unfold creditTrace creditPrefixTrace creditRunTrace
    simp only [List.length_append]
    repeat' split <;> simp
  dsimp only [r] at losses gate
  unfold DispatchSchedule at h
  dsimp only at h
  split at h
  · rw [h, List.length_append]
    omega
  · split at h
    · rw [h]
      simp only [List.length_append]
      omega
    · obtain ⟨probes, anti, scan, fallback, rfl⟩ := h
      have probe := probeScanBound scan
      have last := antiBound fallback
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem timer_timing_equal : TimerTimingExpected := by
  intro base sp conn clock r trace scheduled
  obtain ⟨body, ran, rfl⟩ := scheduled
  have bound := dispatchBound ran
  have prefixLen : (entryTrace base sp).length = 10 := by simp [entryTrace]
  have suffixLen : (finishTrace base conn sp).length = 10 := by simp [finishTrace, restoreTailTrace]
  simp only [List.length_append, prefixLen, suffixLen]
  omega

end Quic.SetLossTimer.RFC9002.RISCV64
