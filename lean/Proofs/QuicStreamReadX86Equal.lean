import Proofs.QuicStreamReadX86Run
import Proofs.QuicStreamReadX86Safety

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract

private theorem Loaded.checked {os : OS} {l : Load os.profile} {s t : State} {es : List Access}
    (loaded : Loaded os l s) (run : (machine os).run l s es t) :
    (machine os).abi l s t ∧ Disclosure (machine os) (key l s) s t ∧
      SafeEvents os (key l s) es ∧ es.length ≤ workBound (key l s) ∧
      (∀ e ∈ es, (machine os).ordinary l.actualEntry e) := by
  obtain ⟨abi, disclosure, ordinary, trace⟩  := loaded.certified run
  have ⟨safe, bound⟩ := invocationSafety loaded.geometry (metadata (s.cpu.mem.readSize .q) (key l s).arena)
  exact ⟨abi, disclosure, trace ▸ safe, trace ▸ bound, ordinary⟩

private theorem loadedTargets (p : Profile) : LoadPreserved p := by
  intro l
  rw [l.callIdentity, l.entryIdentity, BitVec.add_assoc, BitVec.add_comm l.slide l.displacement,
    ← BitVec.add_assoc, l.linkedTarget]

theorem x86_64_equal (os : OS) : Baseline.Equal (requirements (machine os)) := by
  let m := machine os
  have status : Across m fun l s _ t => StatusAgrees m (m.key l s) s t :=
    fun _ _ _ _ loaded run => (loaded.checked run).2.1.1
  have capacity : Across m fun l s _ t => destinationFits (m.key l s).values → m.status t ≠ 1 := by
    intro l s es t loaded run fit
    have r := status l s es t loaded run
    change m.status t = (result m (m.key l s) s).status.toBitVec at r
    rw [r]
    unfold result reference destinationFits at *
    rw [if_neg (Nat.not_lt.mpr fit)]
    split
    · decide
    split
    · decide
    split
    · exact (show (2#64) ≠ 1#64 by decide)
    · exact (show (0#64) ≠ 1#64 by decide)
  have output : Across m fun l s _ t => OutputAgrees m (m.key l s) s t :=
    fun _ _ _ _ loaded run => (loaded.checked run).2.1.2.1
  have independent : Across m fun l s es t => OutputAgrees m (m.key l s) s t ∧
      ∀ e ∈ es, ∀ a w, e.read = some (a, w) →
        ∀ i < w, ¬ (destinationRegion (m.key l s)).Contains (address a i) := by
    intro l s es t loaded run
    refine ⟨output l s es t loaded run, ?_⟩
    intro e mem a w read i pos
    obtain ⟨_, region, loan, inside⟩ := ((loaded.checked run).2.2.1 e mem).2.2.1 a w read
    exact within_separate loaded.geometry loan inside pos
  have rollback : Across m fun l s _ t => MemoryFrame m (m.key l s) s t :=
    fun _ _ _ _ loaded run => (loaded.checked run).2.1.2.2
  have commits : Across m fun l s _ t => Disclosure m (m.key l s) s t :=
    fun _ _ _ _ loaded run => (loaded.checked run).2.1
  have footprint : Across m fun l s es t => Borrowed os.profile (m.key l s) (m.outside s) ∧
      m.frame s t ∧ MemoryFrame m (m.key l s) s t ∧ ∀ e ∈ es, Safe os.profile (m.key l s) e := by
    intro l s es t loaded run
    have facts := loaded.checked run
    exact ⟨loaded.borrowed, facts.1.2.2.2, facts.2.1.2.2, facts.2.2.1⟩
  have abi : Across m fun l s _ t => m.abi l s t :=
    fun _ _ _ _ loaded run => (loaded.checked run).1
  have execution : (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m (fun l s es _ => es.length ≤ workBound (m.key l s)) := by
    refine ⟨?_, fun _ _ _ _ loaded run => (loaded.checked run).2.2.2.1⟩
    intro l s loaded
    obtain ⟨t, run, _⟩ := loaded.runFunctional
    exact ⟨_,t,run⟩
  have trace : Pair m Eq := traceAgree
  have disclosure : Across m fun l s _ t =>
      Provenance (m.key l s) (m.word s) (m.publicHeader s) (m.payloadLoan s) ∧
        Disclosure m (m.key l s) s t :=
    fun _ _ _ _ loaded run => ⟨loaded.provenance, (loaded.checked run).2.1⟩
  have timing : ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum := by
    intro charge l s es t l' s' es' t' loaded loaded' run run' same
    exact congrArg (fun accesses => (accesses.map charge).sum)
      (trace l s es t l' s' es' t' loaded loaded' run run' same)
  have interaction : Across m fun l _ es _ => ∀ e ∈ es, m.ordinary l.actualEntry e :=
    fun _ _ _ _ loaded run => (loaded.checked run).2.2.2.2
  exact {
    referenceStatus := status
    sufficientCapacity := capacity
    referenceOutput := output
    priorContentsIndependent := independent
    rollback := rollback
    commitPropagation := commits
    memoryBounds := footprint
    resourceOwnership := ⟨footprint,interaction⟩
    lifetime := ⟨execution,interaction⟩
    noBorrowedPendingAccess := interaction
    cancellationSafety := interaction
    noDoubleRelease := interaction
    transferredObligations := interaction
    calleePreconditions := interaction
    callingConvention := ⟨loadedTargets os.profile,abi⟩
    concurrency := ⟨footprint,interaction⟩
    memoryOrdering := interaction
    terminationAndBounds := execution
    progressAssumptions := ⟨execution,interaction⟩
    confidentialityClassification := disclosure
    publicControlAndAddresses := trace
    callerConfidentialityObligations := trace
    timingModel := timing
    permittedDisclosure := disclosure
    otherTimingClaims := timing
    interactionReference := interaction
    effectPaths := ⟨rollback,interaction⟩
    queuedOwnership := interaction
    integrationClaims := interaction
  }

theorem linux_equal : LinuxExpected := x86_64_equal .linux
theorem macos_equal : MacosExpected := x86_64_equal .macos
theorem windows_equal : WindowsExpected := x86_64_equal .windows

end Quic.StreamRead.X86_64
