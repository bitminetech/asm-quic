import Expected.QuicRingTidyRegistered
import Proofs.QuicRingTidyARM64Bytes
import Proofs.QuicRingTidyARM64Lease
import Proofs.QuicRingTidyX86Bytes
import Proofs.QuicRingTidyX86Lease
import Proofs.QuicRingTidyRVBytes
import Proofs.QuicRingTidyRVLease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline

private theorem assemble (s : Scope) (returns : s.statusAndReturn) (outputs : s.output)
    (bounds : s.bounds) (observations : s.observations) (disclosure : s.disclosure)
    (timing : s.timing) (internal : s.noExternalEffects) : Equal (requirements s) where
  referenceStatus := returns
  sufficientCapacity := returns
  referenceOutput := ⟨outputs, scan_matches_reference⟩
  priorContentsIndependent := disclosure
  rollback := ⟨returns, internal⟩
  commitPropagation := ⟨returns, internal⟩
  memoryBounds := ⟨bounds, byte_effects⟩
  resourceOwnership := ⟨bounds, internal⟩
  lifetime := ⟨returns, internal⟩
  noBorrowedPendingAccess := internal
  cancellationSafety := internal
  noDoubleRelease := internal
  transferredObligations := internal
  calleePreconditions := internal
  callingConvention := returns
  concurrency := ⟨bounds, internal⟩
  memoryOrdering := internal
  terminationAndBounds := returns
  progressAssumptions := ⟨returns, internal⟩
  confidentialityClassification := ⟨disclosure, observations⟩
  publicControlAndAddresses := observations
  callerConfidentialityObligations := observations
  timingModel := timing
  permittedDisclosure := ⟨disclosure, observations⟩
  otherTimingClaims := timing
  interactionReference := internal
  effectPaths := ⟨returns, internal⟩
  queuedOwnership := internal
  integrationClaims := internal

private theorem scan_public (a b : Nat → Bool) (capacity head count : Nat)
    (inside : head < capacity) (same : ∀ i, i < capacity → a i = b i) :
    scan a capacity head count = scan b capacity head count := by
  induction count generalizing head with
  | zero => rfl
  | succ n ih =>
    have nextInside : advanceHead capacity head < capacity := by
      unfold advanceHead
      split <;> omega
    simp only [scan, same head inside, ih _ nextInside]

theorem portable_disclosure : PortableDisclosure := by
  intro left right metadata records metadataExtent recordsExtent layout eq a start finish
  obtain ⟨capacity, head, count, live⟩ := eq
  have rightLayout : Layout metadata records metadataExtent recordsExtent
      (loadWord right metadata) (loadWord right (metadata + 8)) (loadWord right (metadata + 16)) := by
    rwa [← capacity, ← head, ← count]
  have leftEq := (byte_effects left metadata records metadataExtent recordsExtent layout).1
  have rightEq := (byte_effects right metadata records metadataExtent recordsExtent rightLayout).1
  rw [leftEq, rightEq]
  rw [← capacity, ← head, ← count, ← scan_public _ _ _ _ _ layout.headBound live]
  by_cases low : a < metadata + 16
  · have atHead : metadata + 8 ≤ a ∧ a < metadata + 8 + 8 := by omega
    have outsideCount : ¬ (metadata + 16 ≤ a ∧ a < metadata + 16 + 8) := by omega
    simp only [storeWord, dif_pos atHead, dif_neg outsideCount]
  · have atCount : metadata + 16 ≤ a ∧ a < metadata + 16 + 8 := by omega
    simp only [storeWord, dif_pos atCount]

private theorem armTiming : ArmTiming := by
  intro base left right retire cost a b eq
  obtain ⟨ev, t, u, leftSteps, rightSteps, leftPC, rightPC, _⟩ :=
    ARM64.trace_noninterference base left right a b eq
  exact ⟨ev, ev, t, u, leftSteps, rightSteps, leftPC, rightPC, rfl⟩

private theorem x86Timing : X86Timing := by
  intro base left right retire cost a b eq
  obtain ⟨ev, t, u, leftSteps, rightSteps, leftPC, rightPC, _⟩ :=
    X86_64.trace_noninterference base left right a b eq
  exact ⟨ev, ev, t, u, leftSteps, rightSteps, leftPC, rightPC, rfl⟩

private theorem rvTiming : RVTiming := by
  intro left right retire cost a b eq
  obtain ⟨pre, scan, post, ls, rs, l, r, lp, rp, lscan, rscan, lend, rend, lpc, rpc⟩ :=
    RISCV64.trace_noninterference left right a b eq
  exact ⟨pre, scan, post, pre, scan, post, ls, rs, l, r, lp, rp, lscan, rscan, lend, rend,
    lpc, eq.2.2.2.1 ▸ rpc, rfl⟩

private theorem armEqual (os : ArmOS) (linked : ARM64.LinkedExecutionExpected os.profile) :
    Equal (requirements (arm os)) :=
  assemble (arm os) linked ARM64.byte_correspondence ARM64.observed_data_lease
    ARM64.trace_noninterference ⟨portable_disclosure, ARM64.trace_scratch⟩ armTiming
    ⟨ARM64.decode_image, by decide +kernel⟩

private theorem x86Equal (os : X86OS) (linked : X86_64.TightLinkedExecutionExpected os.profile) :
    Equal (requirements (x86 os)) :=
  assemble (x86 os) linked X86_64.byte_correspondence X86_64.observed_data_lease
    X86_64.trace_noninterference portable_disclosure x86Timing
    (show (X86_64.encoding.map Prod.snd).all ordinaryX86 = true by decide +kernel)

theorem linuxArm64_equal : LinuxArm64Expected := armEqual .linux ARM64.linux_execution
theorem windowsArm64_equal : WindowsArm64Expected := armEqual .windows ARM64.windows_execution
theorem macosArm64_equal : MacosArm64Expected := armEqual .macos ARM64.macos_execution
theorem linuxX86_equal : LinuxX86Expected := x86Equal .linux X86_64.linux_tight_execution
theorem windowsX86_equal : WindowsX86Expected := x86Equal .windows X86_64.windows_tight_execution
theorem macosX86_equal : MacosX86Expected := x86Equal .macos X86_64.macos_tight_execution
theorem linuxRV64_equal : LinuxRV64Expected :=
  assemble rv64 RISCV64.linked_full_execution RISCV64.byte_correspondence RISCV64.observed_data_lease
    RISCV64.trace_noninterference portable_disclosure rvTiming
    ⟨RISCV64.decode_image, by decide +kernel⟩

end Quic.RingTidy.Registered
