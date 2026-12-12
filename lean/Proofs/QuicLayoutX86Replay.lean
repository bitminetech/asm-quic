import Proofs.QuicLayoutX86Trace

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem knownEffects (os : OS) (load : Load os.profile)
    (s : Cpu) (trace : List Observation) (t : Cpu)
    (entry : (registered os).admitted load s)
    (run : Fetched load.actualEntry s trace t) : ExecutionEffects os load s trace t := by
  obtain ⟨h⟩ := entry
  obtain ⟨witness, finish, proof⟩ := executionEffects h
  obtain ⟨rfl,rfl⟩ := fetched_deterministic run proof.executed
  exact proof

theorem replayLoading (os : OS) : LoadPreserved os.profile := by
  intro load
  rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc, BitVec.add_comm load.slide, ← BitVec.add_assoc, load.linkedTarget]

theorem replayStatus (os : OS) :
    (registered os).All fun load s _ t =>
      (registered os).statusWord t = some (BitVec.ofNat 64 (status ((registered os).reference load s))) := by
  intro load s trace t entry run
  exact congrArg some (knownEffects os load s trace t entry run).status

theorem replayRollback (os : OS) :
    (registered os).All fun _ s _ t => (registered os).statusWord t ≠ some 0 →
      (∀ a, (registered os).read t a = (registered os).read s a) ∧ (registered os).memoryFrame s t := by
  intro load s trace t entry execution failed
  have effect := knownEffects os load s trace t entry execution
  have value := effect.status
  have memory := effect.memory
  generalize (registered os).reference load s = outcome at value memory
  cases outcome with
  | layout r => exact (failed (congrArg some value)).elim
  | small | invalid =>
    change t.mem = s.mem at memory
    refine ⟨?_, trivial⟩
    intro a
    change some (UInt8.ofBitVec (t.mem.read a)) = some (UInt8.ofBitVec (s.mem.read a))
    rw [memory]

theorem replayBound (os : OS) :
    (registered os).All fun _ _ trace _ => trace.length ≤ (registered os).steps := by
  intro load s trace t entry run
  have bound := (knownEffects os load s trace t entry run).bounded
  change trace.length ≤ 76
  omega

theorem replayAllowedReads (os : OS) :
    (registered os).All fun load s trace _ => (registered os).allowedReads load s trace := by
  intro load s trace t ⟨entry⟩ execution
  exact (accesses entry execution).2

theorem replayFootprint (os : OS) :
    (registered os).All fun load s trace _ => Footprint os.profile x86Image (key os load s) trace := by
  intro load s trace t ⟨entry⟩ execution
  exact (accesses entry execution).1

theorem replayABI (os : OS) :
    (registered os).All fun load s _ t => (registered os).returned load s t := by
  intro load s trace t entry run
  exact (knownEffects os load s trace t entry run).abi

theorem replayCapacity (os : OS) :
    (registered os).All fun load s _ t =>
      (registered os).statusWord t = some 1 ↔ (key os load s).outputExtent < resultSize := by
  intro load s trace t entry execution
  rw [replayStatus os load s trace t entry execution]
  let k := key os load s
  change some (BitVec.ofNat 64 (status (evaluate k.configExtent k.outputExtent _))) = some 1 ↔
    k.outputExtent < resultSize
  by_cases short : k.outputExtent < resultSize
  · simp only [evaluate, short, if_true, status]
    decide
  · rw [evaluate, if_neg short]
    split
    · simp [status, short]
    · let bytes := (registered os).configBytes s
      by_cases pass : valid (config bytes)
      · simp only [show valid (config ((registered os).configBytes s)) from pass, if_pos, status, short]
        decide
      · simp only [show ¬valid (config ((registered os).configBytes s)) from pass, if_false, status, short]
        decide

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  have output : (registered os).All fun load s _ t =>
      (registered os).output load s t ((registered os).reference load s) :=
    fun load s trace t entry run => outputEffects (knownEffects os load s trace t entry run)
  have existsRun : ∀ load s, (registered os).admitted load s →
      ∃ trace t, (registered os).fetched load s trace t := by
    intro load s ⟨entry⟩
    obtain ⟨trace,t,effects⟩ := executionEffects entry
    exact ⟨trace,t,effects.executed⟩
  have execution := And.intro existsRun (replayBound os)
  have abi := replayABI os
  have allowed := replayAllowedReads os
  have footprints := replayFootprint os
  have traceEq := publicTrace os
  have rollback := replayRollback os
  have interaction : (registered os).All fun load s trace t =>
      (registered os).allowedReads load s trace ∧ (registered os).returned load s t :=
    fun load s trace t entry run =>
      ⟨allowed load s trace t entry run, abi load s trace t entry run⟩
  have disclosure : (registered os).All fun load s trace t =>
      (registered os).allowedReads load s trace ∧
      (registered os).output load s t ((registered os).reference load s) ∧
      (registered os).statusWord t = some (BitVec.ofNat 64 (status ((registered os).reference load s))) :=
    fun load s trace t entry run =>
      ⟨allowed load s trace t entry run, output load s trace t entry run, replayStatus os load s trace t entry run⟩
  have timing : ∀ timing env load s t trace other final observations,
      (registered os).admitted load s → (registered os).admitted load other →
      (registered os).publicKey load s = (registered os).publicKey load other →
      (registered os).fetched load s trace t → (registered os).fetched load other observations final →
      timed timing env trace = timed timing env observations := by
    intro timing env load s t trace other final observations entry otherEntry same run otherRun
    rw [traceEq load s t trace other final observations entry otherEntry same run otherRun]
  exact
    { referenceStatus := replayStatus os
      sufficientCapacity := replayCapacity os
      referenceOutput := output
      priorContentsIndependent := ⟨traceEq,allowed⟩
      rollback := rollback
      commitPropagation := output
      memoryBounds := footprints
      resourceOwnership := ⟨footprints,interaction⟩
      lifetime := ⟨execution,interaction⟩
      noBorrowedPendingAccess := interaction
      cancellationSafety := interaction
      noDoubleRelease := interaction
      transferredObligations := interaction
      calleePreconditions := interaction
      callingConvention := ⟨replayLoading os,abi⟩
      concurrency := ⟨footprints,interaction⟩
      memoryOrdering := interaction
      terminationAndBounds := execution
      progressAssumptions := ⟨execution,interaction⟩
      confidentialityClassification := disclosure
      publicControlAndAddresses := traceEq
      callerConfidentialityObligations := traceEq
      timingModel := timing
      permittedDisclosure := disclosure
      otherTimingClaims := timing
      interactionReference := interaction
      effectPaths := ⟨rollback,interaction⟩
      queuedOwnership := interaction
      integrationClaims := interaction }

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.Layout.X86_64
