import Expected.QuicSetLossTimerRFCARM64Timing

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (ptr)
open Quic.PTOPeriodUncapped (PublicWords)

set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

private theorem routeLength (base conn : Word) (w : PublicWords) :
    (publicRouteTrace base conn w).length ≤ 7 := by
  unfold publicRouteTrace
  split <;> (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)

private theorem fullLength (base conn input output : Word) (w : PublicWords) :
    (publicFullTrace base conn input output w).length ≤ 29 := by
  have route := routeLength base conn w
  unfold publicFullTrace
  split
  · (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
  · split
    · simp only [publicSuccessTrace, List.length_append, List.length_cons, List.length_nil,
        List.length_map, Nat.zero_add, Nat.reduceAdd]
      omega
    · unfold publicOverflowTrace
      dsimp only
      let spread := Quic.PTOPeriodUncapped.basePeriod w.variance
      let smooth := spread + w.smooth
      let total := smooth + if w.space = 2 then w.delay else 0
      by_cases first : w.variance >>> (62 : Nat) ≠ 0
      · simp only [if_pos first, List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd]
        decide
      · rw [if_neg first]
        by_cases second : smooth.toNat < spread.toNat
        · rw [if_pos second]
          change 15 ≤ 29
          decide
        · rw [if_neg second]
          by_cases third : total.toNat < smooth.toNat
          · rw [if_pos third]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
            omega
          · rw [if_neg third]
            by_cases small : 64 ≤ Quic.PTOPeriodUncapped.backoff w.count
            · rw [if_pos small]
              simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
                Nat.zero_add, Nat.reduceAdd]
              omega
            · rw [if_neg small]
              simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
                Nat.zero_add, Nat.reduceAdd]
              omega

private theorem computeLength (path : ProbeCall) (base sp conn origin originValue : Word) (w : PublicWords) :
    (publicProbeCompute path base sp conn origin originValue w).length ≤ (match path with | .inFlight => 42 | .antiDeadlock => 43) := by
  have leaf := fullLength (ptoBase base) conn (sp + 48) (sp + 56) w
  have tail : (publicPeriodReturn path base sp (Quic.PTOPeriodUncapped.result w).1).length ≤ 3 := by
    unfold publicPeriodReturn
    split <;> (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
  have arithmetic : (computedDeadlineTrace path base originValue
      ((Quic.PTOPeriodUncapped.result w).2.getD unset)).length ≤ 5 := by
    unfold computedDeadlineTrace
    dsimp only
    split <;> split <;> (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
  cases path <;>
    simp only [publicProbeCompute, publicPeriodCall, publicOrigin, List.length_append,
      List.length_map, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] <;> omega

private theorem eligibilityLength (base sp conn packet flight index flags : Word) :
    (publicEligibility base sp conn packet flight index flags).length ≤ 12 := by
  unfold publicEligibility
  split
  · (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
  · split <;> split <;> (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)

private theorem probeLength (base sp conn flags : Word) (r : Recovery) (space : Space) :
    (publicProbeSpace base sp conn flags r space).length ≤ 71 := by
  have eligible := eligibilityLength base sp conn (Quic.SetLossTimer.spaceBase conn space)
    (r.space space).inFlight space.id flags
  let input : PublicWords := ⟨space.id, r.smooth, r.variance, r.delay, r.backoff⟩
  have compute := computeLength .inFlight base sp conn
    (Quic.SetLossTimer.spaceBase conn space + spaceSentOffset) (r.space space).lastSent input
  dsimp [input] at compute
  unfold publicProbeSpace
  dsimp only
  split <;>
    simp only [publicLookup, stackSpaceTrace, List.length_append, List.length_cons, List.length_nil,
      List.length_map, Nat.zero_add, Nat.reduceAdd] <;> omega

private theorem antiLength (base sp conn clock : Word) (i : Inputs) :
    (publicAntiPart base sp conn clock i).length ≤ 56 := by
  let r := i.recovery
  let input : PublicWords := ⟨0, r.smooth, r.variance, r.delay, r.backoff⟩
  have compute : (publicProbeCompute .antiDeadlock base sp conn clock r.now input).length ≤ 43 :=
    computeLength .antiDeadlock base sp conn clock r.now input
  have gate : (publicAntiGate base conn i).length ≤ 10 := by
    unfold publicAntiGate
    split
    · unfold publicPeerGate
      split <;> split <;> (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
    · (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
  unfold publicAntiPart
  dsimp only
  split
  · simp only [List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd]
    change (publicAntiGate base conn i).length +
      (2 + (publicProbeCompute .antiDeadlock base sp conn clock r.now input).length + 1) ≤ 56
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd]
    change (publicAntiGate base conn i).length + 0 ≤ 56
    omega

theorem timer_timing_equal : TimerTimingExpected := by
  intro base s
  dsimp only
  constructor
  · let i := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
    let r := i.recovery
    have scan : (lossScanTrace base s).length = 68 := rfl
    have gate : (publicLossGate base (ptr s 0) (lossMinimum r)).length ≤ 5 := by
      unfold publicLossGate
      split <;> (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
    have credit : (amplificationTrace base (ptr s 0) r.role r.flags).length ≤ 14 := by
      unfold amplificationTrace amplificationPrefixTrace
      split <;> split <;> (simp only [publicInvalidTrace, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.zero_add, Nat.reduceAdd]; omega)
    have p0 := probeLength base (frame s) (ptr s 0) r.flags r .initial
    have p1 := probeLength base (frame s) (ptr s 0) r.flags r .handshake
    have p2 := probeLength base (frame s) (ptr s 0) r.flags r .application
    have anti := antiLength base (frame s) (ptr s 0) (ptr s 1) i
    let before := (publicLossGate base (ptr s 0) (lossMinimum r)).length
    let amp := (amplificationTrace base (ptr s 0) r.role r.flags).length
    let scan0 := (publicProbeSpace base (frame s) (ptr s 0) r.flags r .initial).length
    let scan1 := (publicProbeSpace base (frame s) (ptr s 0) r.flags r .handshake).length
    let scan2 := (publicProbeSpace base (frame s) (ptr s 0) r.flags r .application).length
    let suffix := (publicAntiPart base (frame s) (ptr s 0) (ptr s 1) i).length
    unfold beforeCommit
    dsimp only
    split
    · simp only [List.length_append, List.length_cons, List.length_nil, scan,
        commitTail, Nat.zero_add, Nat.reduceAdd]
      change 68 + before + 0 + 6 ≤ 365
      omega
    · split
      · simp only [List.length_append, List.length_cons, List.length_nil, scan,
          commitTail, Nat.zero_add, Nat.reduceAdd]
        change 68 + before + (amp + 0) + 6 ≤ 365
        omega
      · unfold publicProbePart
        dsimp only
        split
        · simp only [List.length_append, List.length_cons, List.length_nil, scan,
            commitTail, Nat.zero_add, Nat.reduceAdd]
          change 68 + before + (amp + (1 + (scan0 + scan1 + scan2) + 2 + suffix)) + 6 ≤ 365
          omega
        · simp only [List.length_append, List.length_cons, List.length_nil, scan,
            commitTail, Nat.zero_add, Nat.reduceAdd]
          change 68 + before + (amp + (1 + (scan0 + scan1 + scan2) + 2 + 0)) + 6 ≤ 365
          omega
  · intro other stack conn clock inputs
    have frames : frame s = frame other := by
      simp only [frame, stack]
    have loss : lossScanTrace base s = lossScanTrace base other := by
      simp only [lossScanTrace, prefixTrace, frames, stack, conn]
    unfold beforeCommit commitTail
    dsimp only
    rw [loss, inputs, frames, conn, clock]

end Quic.SetLossTimer.RFC9002.ARM64
