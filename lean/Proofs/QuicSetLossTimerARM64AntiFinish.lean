import Expected.QuicSetLossTimerARM64AntiSchedule
import Proofs.QuicSetLossTimerARM64AntiGate
import Proofs.QuicSetLossTimerARM64ProbeScan

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (stableImage subApart separateOffset)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem slot {a sp : Word} {n : Nat} (sep : apart a n sp 80)
    (j : Nat) (fits : j+8 ≤ 80) : apart a n (sp + BitVec.ofNat 64 j) 8 := by
  simpa only [BitVec.add_zero] using subApart sep (i := 0) (j := j) (m := n) (n := 8)
    (by omega) fits

private theorem gateBound (s : State) (base : Word) : (antiGateTrace base s).length ≤ 9 := by
  unfold antiGateTrace
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem continuationBound (base : Word) (s : State) (origin period : Word) :
    (periodReturnTrace .antiDeadlock base s ++ originTrace .antiDeadlock base s ++
      computedDeadlineTrace .antiDeadlock base origin period).length ≤ 10 := by
  have a : (periodReturnTrace .antiDeadlock base s).length ≤ 3 := by
    unfold periodReturnTrace
    split <;> simp
  have b : (originTrace .antiDeadlock base s).length = 2 := rfl
  have c : (computedDeadlineTrace .antiDeadlock base origin period).length ≤ 5 := by
    unfold computedDeadlineTrace
    dsimp only
    split <;> split <;> simp
  simp only [List.length_append, b]
  omega

theorem anti_gate_public (base : Word) (s : State) :
    antiGateTrace base s = publicAntiGate base (ptr s 19) (ptr s 21)
      (s.mem.read64 (serverAddress s)) (s.mem.read64 (probeFlagsAddress s)) := rfl

theorem anti_finish_schedule_equal : AntiFinishScheduleExpected := by
  intro base s entry
  obtain ⟨u, gate, gatePC, gateStatus, gateMem, gateSP, gateRegs, args⟩ :=
    anti_gate_equal base s entry.timerImage entry.running entry.pc
      (fun _ => entry.roleReadable) (fun _ _ => entry.flagsReadable)
  have uConn := gateRegs 19 (by decide) (by decide) (by decide)
  have first := LinkedFetched.timer gate (.done u)
  have ran : LinkedFetched base s (antiGateTrace base s) u := by
    simpa only [List.append_nil] using first
  have len := gateBound s base
  by_cases eligible : antiEligible s
  · obtain ⟨connArg, spaceArg⟩ := args eligible
    have pc : u.pc = addr base 72 := by simpa only [eligible, if_true] using gatePC
    have timer : HasImage base u.mem := gateMem ▸ entry.timerImage
    have period : Quic.PTOPeriod.ARM64.HasImage (ptoBase base) u.mem := gateMem ▸ entry.periodImage
    have clock : originAddress .antiDeadlock u = savedClockAddress s := by
      change u.mem.read64 (u.sp+64) = s.mem.read64 (s.sp+64)
      rw [gateMem, gateSP]
    have readInputs (off : Word) (h : off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset]) :
        u.mem.canRead (ptr u 0 + off) 8 = true := by
      rw [connArg, gateMem]
      exact entry.inputWordsReadable off h
    have atCall : PeriodCallEntry .antiDeadlock base u := by
      refine ⟨timer, period, pc, gateStatus, ?_, (timer ⟨76, by decide⟩).1, connArg ▸ entry.connExtent,
        ?_, ?_, ?_, ?_, separateOffset u.sp (i := 48) (m := 8) (j := 56) (n := 8)
          (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [gateSP]; exact entry.stackAligned
      · rw [gateSP]; exact entry.inputExtent
      · rw [gateSP]; exact entry.outputExtent
      · rw [connArg, gateSP]; exact slot entry.connStack 48 (by decide)
      · rw [connArg, gateSP]; exact slot entry.connStack 56 (by decide)
      · rw [gateSP]; exact entry.indexTimerCode
      · rw [gateSP]; exact entry.indexPeriodCode
      · rw [gateSP]; exact entry.outputPeriodCode
      · rw [gateMem, gateSP]; exact entry.indexWritable
      · rw [gateMem, gateSP]; exact entry.outputWritable
      · rw [gateMem, gateSP]; exact entry.indexReadable
      · exact readInputs _ (by simp)
      · exact readInputs _ (by simp)
      · exact readInputs _ (by simp)
      · exact readInputs _ (by simp)
    have probe : ProbeCallEntry .antiDeadlock base u := by
      refine ⟨atCall, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [gateSP]; exact entry.outputTimerCode
      · rw [gateMem, gateSP]; exact entry.outputReadable
      · intro _; rw [gateMem, gateSP]; exact entry.clockSlotReadable
      · rw [gateMem, clock]; exact entry.clockReadable
      · rw [clock, gateSP]; exact slot entry.clockStack 48 (by decide)
      · rw [clock, gateSP]; exact slot entry.clockStack 56 (by decide)
    obtain ⟨start, ret, due, before, payload, leaf, after, duePC, alive, stack, mem,
      result, preserved, ptoLength, startConn, startInput, startOutput, retSP, retStatus, retTarget⟩ :=
      probe_access_equal .antiDeadlock base u probe
    have codeAfter : HasImage base due.mem := by
      rw [mem]
      unfold periodCallMemory
      have prepared := stableImage (x := ptr u 1) timer atCall.inputTimerCode
      split
      · exact prepared
      · exact stableImage prepared probe.timerOutputCode
    let t := (due.writeReg64 (.gpr 21) (ptr due 9)).setPC (addr base 88)
    have update : Fetched (program base) due [(addr base 87, [], [])] t :=
      anti_deadlock_update_equal base due codeAfter alive duePC
    let origin := u.mem.read64 (originAddress .antiDeadlock u)
    let continuation := periodReturnTrace .antiDeadlock base ret ++ originTrace .antiDeadlock base ret ++
      computedDeadlineTrace .antiDeadlock base origin (probePeriod u)
    let tail := periodCallTrace .antiDeadlock base u ++
      (Quic.PTOPeriod.ARM64.fullTrace (ptoBase base) start).map asEvent ++
      continuation ++ [(addr base 87, [], [])]
    have tailRun : LinkedFetched base u tail t := by
      have events := LinkedFetched.timer before (LinkedFetched.period leaf
        (LinkedFetched.timer after (LinkedFetched.timer update (.done t))))
      simpa only [List.append_nil, List.append_assoc, tail, continuation, origin] using events
    have bound : tail.length ≤ 44 := by
      have cont : continuation.length ≤ 10 := continuationBound base ret origin (probePeriod u)
      have setup : (periodCallTrace .antiDeadlock base u).length = 4 := rfl
      simp only [tail, List.length_append, List.length_map, setup, List.length_cons, List.length_nil]
      omega
    have intact : ProbeScratch s.sp s.mem t.mem := by
      change ProbeScratch s.sp s.mem due.mem
      rw [mem]
      unfold periodCallMemory
      let m := u.mem.write64 (u.sp+48) (ptr u 1)
      have index : ProbeScratch s.sp s.mem m := by
        dsimp [m]
        rw [gateSP, gateMem]
        exact .index (.same _) _
      split
      · exact index
      · rename_i value equation
        change ProbeScratch s.sp s.mem (m.write64 (u.sp+56) value)
        have out : u.sp + 56 = s.sp + 56 := congrArg (fun p : Word => p+56) gateSP
        rw [out]
        exact .result index value
    let r := recovery s.mem.read64 (ptr s 19) (savedClockAddress s)
    let words : Quic.PTOPeriod.PublicWords := ⟨0, r.smooth, r.variance, r.delay, r.backoff⟩
    have inputs : periodInputs u = words := by
      unfold periodInputs
      rw [spaceArg, connArg, gateMem]
      rfl
    have same : antiGateTrace base s ++ tail = antiFinishTrace base s := by
      have events : Quic.PTOPeriod.ARM64.fullTrace (ptoBase base) start =
          publicFullTrace (ptoBase base) (ptr s 19) (s.sp + 48) (s.sp + 56) words := by
        rw [public_period_trace, startConn, connArg, startInput, startOutput, gateSP, payload, inputs]
      have retEvents : periodReturnTrace .antiDeadlock base ret =
          publicPeriodReturn .antiDeadlock base s.sp (Quic.PTOPeriod.result words).1 := by
        simp only [periodReturnTrace, publicPeriodReturn, retSP, gateSP, retStatus, inputs]
      have originEvents : originTrace .antiDeadlock base ret =
          publicOrigin .antiDeadlock base s.sp (savedClockAddress s) := by
        simp only [originTrace, publicOrigin, retSP, gateSP, retTarget, clock]
      rw [anti_gate_public]
      simp only [antiFinishTrace, publicAntiFinish, show
        ptr s 21 = unset ∧ s.mem.read64 (serverAddress s) = 0#64 ∧
          s.mem.read64 (probeFlagsAddress s) &&& 8#64 = 0#64 from eligible, if_true, tail,
        continuation, events, retEvents, originEvents, publicProbeCompute, origin, clock, gateMem,
        probePeriod, inputs, periodCallTrace, publicPeriodCall, gateSP, List.append_assoc]
      rfl
    refine ⟨t, same ▸ ran.append tailRun, ?_, rfl, alive, stack.trans gateSP,
      (preserved 19 (by decide) (by decide)).trans uConn, ?_, intact⟩
    · rw [← same, List.length_append]
      omega
    · change ptr due 9 = antiCandidate s
      rw [result, clock, gateMem, antiCandidate, if_pos eligible, deadline_period]
      unfold probePeriod Quic.PTOPeriod.result periodInputs
      rw [spaceArg, connArg, gateMem]
      rfl
  · have same : antiGateTrace base s = antiFinishTrace base s := by
      rw [anti_gate_public]
      simp only [antiFinishTrace, publicAntiFinish, if_neg (show ¬(_ ∧ _ ∧ _) from eligible), List.append_nil]
    refine ⟨u, same ▸ ran, same ▸ (show (antiGateTrace base s).length ≤ 53 by omega),
      ?_, gateStatus, gateSP, uConn, ?_, ?_⟩
    · simpa only [eligible, if_false] using gatePC
    · rw [antiCandidate, if_neg eligible]
      exact gateRegs 21 (by decide) (by decide) (by decide)
    · rw [gateMem]
      exact .same _

theorem anti_finish_equal : AntiFinishExpected := by
  intro base s entry
  obtain ⟨t, run, rest⟩ := anti_finish_schedule_equal base s entry
  exact ⟨_, t, run, rest⟩

end Quic.SetLossTimer.ARM64
