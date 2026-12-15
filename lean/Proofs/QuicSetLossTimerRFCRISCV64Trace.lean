import Expected.QuicSetLossTimerRFCRISCV64Trace
import Proofs.QuicSetLossTimerRFCRISCV64Execution

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriod (Word Event)

private def Bounded (base : Word) (s t : RAMMachine) (n : Nat) : Prop :=
  ∃ events, LinkedFetched base s events t ∧ events.length ≤ n

private theorem Bounded.append (h : Bounded base s t n) (k : Bounded base t u m) :
    Bounded base s u (n + m) := by
  obtain ⟨a, ha, na⟩ := h
  obtain ⟨b, hb, nb⟩ := k
  exact ⟨a ++ b, .append ha hb, by simpa using Nat.add_le_add na nb⟩

private theorem Bounded.weaken (h : Bounded base s t n) (le : n ≤ m) :
    Bounded base s t m := by
  obtain ⟨events, trace, bound⟩ := h
  exact ⟨events, trace, Nat.le_trans bound le⟩

private theorem timerBound (h : Fetched base s events t) (le : events.length ≤ n) :
    Bounded base s t n :=
  ⟨events, .timer h, le⟩

private theorem spaceBound (load : Quic.Put24.Contract.Load .linuxRV)
    (s t : Quic.Space.RISCV64.State) (events : List Event)
    (run : SpaceRun load s events t)
    (loc : ∃ sp, events = lossIterationLeafTrace base sp)
    (le : events.length ≤ 7) : Bounded base s.machine t.machine 7 :=
  ⟨events, .space load s t run loc, le⟩

private theorem periodBound {entry : PeriodComputationEntry base sp conn index space clock s fallback r kind}
    (h : PeriodComputationFetched base sp conn index space clock s t fallback r kind entry) :
    Bounded base s t 46 := by
  obtain ⟨returned, call, leaf, length, deadline, _⟩ := h
  have before := timerBound call (n := 6) (by simp [periodSetupTrace])
  have during : Bounded base entry.leaf.p.entry returned 30 :=
    ⟨_, .period leaf ⟨entry.leaf,entry.callee,rfl⟩, length⟩
  have after := timerBound deadline (n := 10) (by
    simp only [List.length_append, periodValueTrace, originTrace, deadlineAddTrace]
    split <;> split <;> split <;> split <;> (simp <;> decide))
  exact (before.append during).append after

private theorem lossBound {entry : LossIterationEntry base sp conn index previous candidate s}
    (h : LossIterationFetched base sp conn index previous candidate s t entry) :
    Bounded base s t 20 := by
  obtain ⟨returned, call, leaf, select, _⟩ := h
  have before := timerBound call (n := 5) (by simp [lookupSetupTrace])
  have during : Bounded base entry.leaf.machine returned.machine 7 :=
    spaceBound _ _ _ _ leaf ⟨sp,rfl⟩ (by simp [lossIterationLeafTrace, Quic.Space.Registered.trace])
  have after := timerBound select (n := 8) (by
    simp only [lossSelectTrace, List.length_append]
    split <;> (simp <;> decide))
  exact (before.append during).append after

private theorem probeBound {entry : ProbeIterationEntry base sp conn clock previous s r kind}
    (h : ProbeIterationFetched base sp conn clock previous s t r kind entry) :
    Bounded base s t 73 := by
  obtain ⟨returned, loaded, gated, call, leaf, read, gate, _, branches, _⟩ := h
  have before := timerBound call (n := 5) (by simp [lookupSetupTrace])
  have during : Bounded base entry.leaf.machine returned.machine 7 :=
    spaceBound _ _ _ _ leaf ⟨sp,rfl⟩ (by simp [probeLookupTrace, Quic.Space.Registered.trace])
  have after := timerBound read (n := 4) (by simp [probeReadTrace])
  have tested := timerBound gate (n := 6) (by
    unfold probeGateTrace
    split
    · (simp <;> decide)
    · split <;> (simp <;> decide))
  have start := ((before.append during).append after).append tested
  rcases branches with ⟨_, advance, _⟩ | ⟨_, computed, updated, p, computation, select, advance, _⟩
  · exact (start.append (timerBound advance (n := 3) (by simp [probeAdvanceTrace]))).weaken (by (simp <;> decide))
  · have selected := timerBound select (n := 2) (by unfold probeUpdateTrace; split <;> (simp <;> decide))
    exact ((start.append (periodBound computation)).append selected).append
      (timerBound advance (n := 3) (by simp [probeAdvanceTrace]))

private theorem antiBound (h : AntiDispatchFetched base sp conn clock app previous s t i) :
    Bounded base s t 59 := by
  obtain ⟨gated, gate, _, branches, _⟩ := h
  have start := timerBound gate (n := 12) (by
    unfold antiGateTrace antiFlightTrace antiRoleTrace antiAckTrace
    simp only [List.length_append]; repeat' split <;> simp)
  rcases branches with ⟨_, rfl⟩ | ⟨_, space, computed, p, computation, finish, _⟩
  · exact start.weaken (by (simp <;> decide))
  · exact (start.append (periodBound computation)).append (timerBound finish (n := 1) (by (simp <;> decide)))

private theorem dispatchBound {entry : DispatchAccess base sp conn clock i s}
    (h : DispatchFetched base sp conn clock i s t entry) :
    Bounded base s t 361 := by
  obtain ⟨scanned, gated, scan, gate, _, branches, _⟩ := h
  obtain ⟨u, v, next, last, a, b, c⟩ := scan
  have losses := ((lossBound a).append (lossBound b)).append (lossBound c)
  have tested := timerBound gate (n := 5) (by
    unfold lossGateTrace
    split <;> simp)
  have start := losses.append tested
  rcases branches with ⟨_, rfl⟩ | ⟨_, checked, credit, _, alternatives⟩
  · exact start.weaken (by decide)
  have afterCredit := start.append (timerBound credit (n := 17) (by
    unfold creditTrace creditPrefixTrace creditRunTrace
    simp only [List.length_append]; repeat' split <;> simp))
  rcases alternatives with ⟨_, rfl⟩ | ⟨_, initialized, probed, p, reset, _, probe, anti⟩
  · exact afterCredit.weaken (by decide)
  obtain ⟨u', v', next', last', d, e, f⟩ := probe
  have probes := ((probeBound d).append (probeBound e)).append (probeBound f)
  exact ((afterCredit.append (timerBound reset (n := 1) (by simp))).append probes).append (antiBound anti)

theorem timer_trace_equal : TimerTraceExpected := by
  intro base stack conn clock i s pc sp con time admission
  obtain ⟨entered, ready, t, access, exitAccess, entry, dispatch, finish, finalPC, _, _, status, _⟩ :=
    timer_execution_equal base stack conn clock i s pc sp con time admission
  obtain ⟨body, run, bound⟩ := dispatchBound dispatch
  refine ⟨t, body, .append (.append (.timer entry) run) (.timer finish), ?_, finalPC, status⟩
  simp only [List.length_append]
  have entryLen : (entryTrace base (stack - 64)).length = 10 := by simp [entryTrace]
  have exitLen : (finishTrace base conn (stack - 64)).length = 10 := by
    simp [finishTrace, restoreTailTrace]
  omega

end Quic.SetLossTimer.RFC9002.RISCV64
