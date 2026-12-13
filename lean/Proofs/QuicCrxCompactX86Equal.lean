import Proofs.QuicCrxCompactX86Observation
import Proofs.QuicCrxCompactX86Trace
import Proofs.QuicCrxCompactX86CountResult

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def completeTrace {os : OS} (l : Load os.profile) (s : State) : List Observation :=
  if inputCount s ≤ 4 then checkedTrace l s else countTrace (key l s)

structure Canonical {os : OS} (l : Load os.profile) (s t : State) : Prop where
  run : Chain ((machine os).step l) s (completeTrace l s) t
  done : (machine os).complete l t
  abi : (machine os).abi l s t
  functional : ((machine os).status t, (machine os).byte t) = result (machine os) l s
  traceSafe : ∀ o ∈ completeTrace l s, Safe os.profile (linkedImage os.profile) s.cpu.mem.read (key l s) o
  bound : (completeTrace l s).length ≤ 128 + 7*moved s.cpu.mem.read (key l s)

theorem canonical {os : OS} {l : Load os.profile} {s : State} (entry : Entered (machine os) l s) :
    ∃ t, Canonical l s t := by
  by_cases count : inputCount s ≤ 4
  · obtain ⟨t, run, facts⟩ := checkedRun entry count
    have h := checkedResultExpected entry count facts
    exact ⟨t, by simpa only [completeTrace, if_pos count] using run,
      facts.complete, facts.abi, h, by simpa only [completeTrace, if_pos count] using checkedTraceSafe entry count,
      by simpa only [completeTrace, if_pos count] using checkedTraceBound (l := l) count⟩
  · have large : 4 < (s.cpu.mem.readSize .q (offset s.cpu.regs.rdi countOffset)).toNat := by
      rw [← readWordLayout]
      exact Nat.lt_of_not_ge count
    obtain ⟨t, run, done, abi, code, mem⟩ := countReject entry large
    refine ⟨t, by simpa only [completeTrace, if_neg count] using run, done, abi, ?_,
      by simpa only [completeTrace, if_neg count] using countTraceSafe entry, ?_⟩
    · rw [excessiveCountExpected large]
      exact Prod.ext code (congrArg Mem.read mem)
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
    (∀ o ∈ trace, Safe os.profile (linkedImage os.profile) s.cpu.mem.read (key l s) o) ∧
      trace.length ≤ 128 + 7*moved s.cpu.mem.read (key l s) := by
  obtain ⟨u, h⟩ := canonical entry
  obtain ⟨tail, whole, rest⟩ := chainPrefix (step := (machine os).step l)
    (deterministic l.actualEntry (resume l)) run h.run (stopped (base := l.actualEntry) h.done)
  refine ⟨fun o mem => h.traceSafe o (by rw [whole]; exact List.mem_append_left _ mem), ?_⟩
  have le := h.bound
  rw [whole, List.length_append] at le
  omega

theorem canonicalTracePublic {os : OS} {l l' : Load os.profile} {s s' : State}
    (entry : Entered (machine os) l s)
    (agree : agreement (machine os) l l' s s') :
    completeTrace l s = completeTrace l' s' := by
  have pub := publicInput agree
  unfold completeTrace
  rw [← pub.count]
  split
  · rename_i yes
    exact checkedTracePublic entry agree yes
  · exact congrArg countTrace agree.1

theorem statusMatches (os : OS) :
    Completed (machine os) (fun l s _ t => (machine os).status t = (result (machine os) l s).1) :=
  fun _ _ _ _ entry run done => congrArg Prod.fst (completedFacts entry run done).2.1

theorem enoughCapacity (os : OS) : Completed (machine os) fun l s _ t =>
    endOf (Quic.CrxCompact.decode ((machine os).byte s) (key l s).space (key l s).block).ranges ≤ capacity →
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
    (Quic.Reference.CrxCompact.status (Quic.CrxCompact.decode s.cpu.mem.read (key l s).space (key l s).block)) at status
  have code : Quic.Reference.CrxCompact.status (Quic.CrxCompact.decode s.cpu.mem.read (key l s).space (key l s).block) = 0 := good.1
  rw [code] at status
  exact rejected status

theorem countOver {s : State} (h : 4 < inputCount s) :
    4 < (s.cpu.mem.readSize .q (offset s.cpu.regs.rdi countOffset)).toNat := by
  rw [← readWordLayout]
  exact h

theorem matchingFrame (os : OS) : Frame (machine os) := by
  intro l s trace t entry run done addr k head slots bytes
  have output := referenceOutput os l s trace t entry run done
  rw [output]
  by_cases count : inputCount s ≤ 4
  · exact frameExpected entry count addr head slots bytes
  · rw [excessiveCountExpected (countOver (Nat.lt_of_not_ge count))]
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
  · rw [excessiveCountExpected (countOver (Nat.lt_of_not_ge count)),
      excessiveCountExpected (countOver (s := s') (show 4 < inputCount s' by rw [← pub.count]; exact Nat.lt_of_not_ge count))]
    exact ⟨rfl, agree.2⟩

theorem publicTrace (os : OS) : Paired (machine os) (fun _ _ a _ b _ => a = b) := by
  intro l l' s s' a b t t' entry entry' agree run run' done done'
  rw [(completedFacts entry run done).1, (completedFacts entry' run' done').1]
  exact canonicalTracePublic entry agree

theorem timingMatches (os : OS) :
    Paired (machine os) (fun _ _ a _ b _ => ∀ c f, duration c f a = duration c f b) := by
  intro l l' s s' a b t t' entry entry' agree run run' done done' c f
  rw [publicTrace os l l' s s' a b t t' entry entry' agree run run' done done']

private theorem effectsOfStep {base stop : Word} {s t : State} {o : Observation}
    (h : step base stop s o t) : o.effects = [] := by
  obtain ⟨_, _, _, _, _, rfl, _⟩ := h
  rfl

theorem noEffects (os : OS) :
    AllRuns (machine os) (fun _ _ trace _ => trace.flatMap Observation.effects = []) := by
  intro l s trace t entry run
  clear entry
  induction run with
  | nil => rfl
  | next h _ ih => rw [List.flatMap_cons, effectsOfStep h, ih]; rfl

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
    ⟨matchingFrame os, fun _ _ _ _ entry run o mem => (prefixFacts entry run).1 o mem⟩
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

end Quic.CrxCompact.X86_64
