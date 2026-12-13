import Proofs.QuicCrxCompactARM64Observation

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def completeTrace {os : OS} (l : Load os.profile) (s : State) : List Observation :=
  if inputCount s ≤ 4 then checkedTrace (key l s) s else countTrace l.actualEntry (reg s.cpu 0)

theorem countTraceSupported {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) :
    Supported os s.cpu.mem.read8 (key l s) (countTrace l.actualEntry (reg s.cpu 0)) := by
  have geom : Geometry os.profile (linkedImage os.profile) (key l s) := entry.2.1
  intro o h
  simp [countTrace] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · have permit : AccessSafe os s.cpu.mem.read8 (key l s) ⟨.read, offset (reg s.cpu 0) countOffset, 8⟩ :=
      Or.inl (headerCountFits geom)
    simpa only [site, Nat.mul_zero, offsetZero] using traceData geom 0 (by decide) _ permit
  all_goals exact tracePlain geom _ (by decide)

structure Canonical {os : OS} (l : Load os.profile) (s t : State) : Prop where
  run : Chain ((machine os).step l) s (completeTrace l s) t
  done : (machine os).complete l t
  abi : (machine os).abi l s t
  functional : ((machine os).status t, (machine os).byte t) = result (machine os) l s
  traceSafe : Supported os s.cpu.mem.read8 (key l s) (completeTrace l s)
  bound : (completeTrace l s).length ≤ 128 + 7*moved s.cpu.mem.read8 (key l s)

theorem canonical {os : OS} {l : Load os.profile} {s : State} (entry : Entered (machine os) l s) :
    ∃ t, Canonical l s t := by
  by_cases count : inputCount s ≤ 4
  · obtain ⟨t, run, facts⟩ := checkedRun entry count
    have h := checkedResultExpected entry count facts
    exact ⟨t, by simpa only [completeTrace, if_pos count] using run,
      facts.complete, facts.abi, h, by simpa only [completeTrace, if_pos count] using traceChecked entry count,
      by simpa only [completeTrace, if_pos count] using checkedTraceBound (l := l) count⟩
  · have large : 4 < inputCount s := Nat.lt_of_not_ge count
    obtain ⟨t, run, done, code, mem, abi⟩ := excessiveCount entry large
    refine ⟨t, by simpa only [completeTrace, if_neg count] using run, done, abi, ?_,
      by simpa only [completeTrace, if_neg count] using countTraceSupported entry, ?_⟩
    · rw [excessiveCountExpected large]
      exact Prod.ext code (congrArg Arm64.Memory.read8 mem)
    · simp only [completeTrace, if_neg count, countTrace, List.length_cons, List.length_map, List.length_nil]
      omega

theorem completedFacts {os : OS} {l : Load os.profile} {s t : State} {trace : List Observation}
    (entry : Entered (machine os) l s) (run : Chain ((machine os).step l) s trace t)
    (complete : (machine os).complete l t) :
    trace = completeTrace l s ∧ ((machine os).status t, (machine os).byte t) = result (machine os) l s ∧
      (machine os).abi l s t := by
  obtain ⟨u, h⟩ := canonical entry
  obtain ⟨a,b⟩ := completedUnique (step := (machine os).step l) (deterministic l.actualEntry (resume l))
    run h.run (stopped (base := l.actualEntry) complete) (stopped (base := l.actualEntry) h.done)
  subst t
  exact ⟨a,h.functional,h.abi⟩

theorem prefixFacts {os : OS} {l : Load os.profile} {s t : State} {trace : List Observation}
    (entry : Entered (machine os) l s) (run : Chain ((machine os).step l) s trace t) :
    Supported os s.cpu.mem.read8 (key l s) trace ∧
      trace.length ≤ 128 + 7*moved s.cpu.mem.read8 (key l s) := by
  obtain ⟨u, h⟩ := canonical entry
  obtain ⟨tail, whole, rest⟩ := chainPrefix (step := (machine os).step l)
    (deterministic l.actualEntry (resume l)) run h.run (stopped (base := l.actualEntry) h.done)
  refine ⟨fun o mem => h.traceSafe o (by rw [whole]; exact List.mem_append_left _ mem), ?_⟩
  have le := h.bound
  rw [whole, List.length_append] at le
  omega

theorem canonicalTracePublic {os : OS} {l l' : Load os.profile} {s s' : State}
    (agree : agreement (machine os) l l' s s') :
    completeTrace l s = completeTrace l' s' := by
  have pub := publicInput agree
  unfold completeTrace
  rw [← pub.count]
  split
  · rename_i yes
    exact checkedTracePublic agree yes
  · have eq : l.actualEntry = l'.actualEntry := congrArg Public.entry agree.1
    rw [eq]
    congr 1
    exact pub.space

theorem expectedStatus (m : Bytes) (space block : Word) :
    (expected m space block).1 = BitVec.ofNat 64 (status (decode m space block)) := by
  by_cases valid : status (decode m space block) = 0
  · by_cases zero : (decode m space block).taken = 0
    · simp [expected, compact, valid, zero]
    · simp [expected, compact, valid, zero]
  · simp [expected, compact, valid]

theorem statusMatches (os : OS) :
    Completed (machine os) (fun l s _ t => (machine os).status t = (result (machine os) l s).1) :=
  fun _ _ _ _ entry run done => congrArg Prod.fst (completedFacts entry run done).2.1

theorem enoughCapacity (os : OS) : Completed (machine os) fun l s _ t =>
    endOf (decode ((machine os).byte s) (key l s).space (key l s).block).ranges ≤ capacity →
      (machine os).status t ≠ 1 := by
  intro l s trace t entry run done room
  rw [statusMatches os l s trace t entry run done]
  unfold result
  rw [expectedStatus]
  change BitVec.ofNat 64 (status (inputState s)) ≠ 1
  change endOf (inputState s).ranges ≤ capacity at room
  unfold status
  split
  · decide
  · rw [if_neg (Nat.not_lt.mpr room)]
    decide

theorem referenceOutput (os : OS) : MatchState (machine os) :=
  fun _ _ _ _ entry run done => congrArg Prod.snd (completedFacts entry run done).2.1

theorem rollbackMatches (os : OS) :
    Completed (machine os) (fun _ s _ t => (machine os).status t ≠ 0 →
      (machine os).byte t = (machine os).byte s) := by
  intro l s trace t entry run done rejected
  have status := statusMatches os l s trace t entry run done
  have output := referenceOutput os l s trace t entry run done
  rw [output]
  apply expectedRollback (k := key l s)
  intro good
  dsimp only at status
  unfold result at status
  rw [expectedStatus] at status
  change (machine os).status t = BitVec.ofNat 64
    (Quic.Reference.CrxCompact.status (decode s.cpu.mem.read8 (key l s).space (key l s).block)) at status
  have code : Quic.Reference.CrxCompact.status (decode s.cpu.mem.read8 (key l s).space (key l s).block) = 0 := good.code
  rw [code] at status
  exact rejected status

theorem matchingFrame (os : OS) : Frame (machine os) := by
  intro l s trace t entry run done addr k head slots bytes
  have output := referenceOutput os l s trace t entry run done
  rw [output]
  by_cases count : inputCount s ≤ 4
  · exact frameExpected entry count addr head slots bytes
  · rw [excessiveCountExpected (Nat.lt_of_not_ge count)]
    rfl

theorem publicResults (os : OS) : PublicIndependent (machine os) := by
  intro l l' s s' trace trace' t t' entry entry' agree run run' done done'
  have h := (completedFacts entry run done).2.1
  have h' := (completedFacts entry' run' done').2.1
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.fst h'
  have hc := congrArg Prod.snd h
  have hd := congrArg Prod.snd h'
  dsimp only at ha hb hc hd
  rw [ha, hb, hc, hd]
  have pub := publicInput agree
  by_cases count : inputCount s ≤ 4
  · refine ⟨?_, expectedPublic entry agree count⟩
    have eq := publicStatus (publicDecode pub count)
    unfold result
    rw [expectedStatus, expectedStatus]
    exact congrArg (BitVec.ofNat 64) eq
  · rw [excessiveCountExpected (Nat.lt_of_not_ge count),
      excessiveCountExpected (show 4 < inputCount s' by rw [← pub.count]; exact Nat.lt_of_not_ge count)]
    exact ⟨rfl, agree.2⟩

theorem publicTrace (os : OS) : Paired (machine os) (fun _ _ a _ b _ => a = b) := by
  intro l l' s s' a b t t' entry entry' agree run run' done done'
  rw [(completedFacts entry run done).1, (completedFacts entry' run' done').1]
  exact canonicalTracePublic agree

theorem timingMatches (os : OS) :
    Paired (machine os) (fun _ _ a _ b _ => ∀ c f, duration c f a = duration c f b) := by
  intro l l' s s' a b t t' entry entry' agree run run' done done' c f
  rw [publicTrace os l l' s s' a b t t' entry entry' agree run run' done done']

theorem noEffects (os : OS) :
    AllRuns (machine os) (fun _ _ trace _ => trace.flatMap Observation.effects = []) := by
  intro l s trace t entry run
  have same := (prefixFacts entry run).1
  clear run
  induction trace with
  | nil => rfl
  | cons o tail ih =>
    rw [List.flatMap_cons, (same o List.mem_cons_self).2, List.nil_append]
    exact ih (fun a h => same a (List.mem_cons_of_mem _ h))

theorem terminates (os : OS) : Terminates (machine os) := by
  constructor
  · intro l s entry
    obtain ⟨t, h⟩ := canonical entry
    exact ⟨completeTrace l s, t, h.run, h.done⟩
  · exact fun _ _ _ _ entry run => (prefixFacts entry run).2

theorem equal (os : OS) : Baseline.Equal (requirements (machine os)) := by
  have footprint : Frame (machine os) ∧
      AllRuns (machine os) (fun l s trace _ =>
        ∀ o ∈ trace, Safe os.profile (machine os).image (machine os |>.byte s) (key l s) o) :=
    ⟨matchingFrame os, fun _ _ _ _ entry run o mem => ((prefixFacts entry run).1 o mem).1⟩
  have abi : Completed (machine os) (fun l s _ t => (machine os).abi l s t) :=
    fun _ _ _ _ entry run done => (completedFacts entry run done).2.2
  have output := referenceOutput os
  have independent := publicResults os
  have noAction := noEffects os
  have finite := terminates os
  have rollback := rollbackMatches os
  have trace := publicTrace os
  have timing := timingMatches os
  exact {
    referenceStatus := statusMatches os
    sufficientCapacity := enoughCapacity os
    referenceOutput := output
    priorContentsIndependent := independent
    rollback := rollback
    commitPropagation := fun l s trace t entry run done _ => output l s trace t entry run done
    memoryBounds := footprint
    resourceOwnership := ⟨footprint, noAction⟩
    lifetime := ⟨finite, noAction⟩
    noBorrowedPendingAccess := noAction
    cancellationSafety := noAction
    noDoubleRelease := noAction
    transferredObligations := noAction
    calleePreconditions := noAction
    callingConvention := ⟨linkedLoad, abi⟩
    concurrency := ⟨footprint, noAction⟩
    memoryOrdering := noAction
    terminationAndBounds := finite
    progressAssumptions := ⟨finite, noAction⟩
    confidentialityClassification := ⟨output, independent⟩
    publicControlAndAddresses := trace
    callerConfidentialityObligations := trace
    timingModel := timing
    permittedDisclosure := ⟨output, independent⟩
    otherTimingClaims := timing
    interactionReference := noAction
    effectPaths := ⟨rollback, noAction⟩
    queuedOwnership := noAction
    integrationClaims := noAction }

theorem linuxEqual : LinuxExpected := equal .linux
theorem macosEqual : MacosExpected := equal .macos
theorem windowsEqual : WindowsExpected := equal .windows

end Quic.CrxCompact.ARM64
