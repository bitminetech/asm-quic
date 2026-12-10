import Requirements.QuicVput2X86_64Equal
import Proofs.QuicVput2X86_64

namespace Quic.Vput2.X86_64
open X86

/-- PC and data-address observations from the fetched prefix states. -/
theorem modeled_public_trace (b₁ b₂ : Val) (s₁ s₂ : Cpu)
    (entry₁ : ScopedEntry b₁ s₁) (entry₂ : ScopedEntry b₂ s₂)
    (eq : PublicEquivalent b₁ b₂ s₁ s₂) :
    modeledPCs b₁ s₁ = modeledPCs b₂ s₂ ∧
    modeledDataAddresses b₁ s₁ = modeledDataAddresses b₂ s₂ := by
  rcases eq with ⟨hbase, hinput, houtput, hstack⟩
  constructor
  · rw [modeled_pcs_from_entry b₁ s₁ entry₁.1 entry₁.2.1,
      modeled_pcs_from_entry b₂ s₂ entry₂.1 entry₂.2.1, hbase]
  · rw [modeled_data_addresses_from_entry b₁ s₁ entry₁.1 entry₁.2.1,
      modeled_data_addresses_from_entry b₂ s₂ entry₂.1 entry₂.2.1, hinput, houtput, hstack]

theorem entry_target (base : Val) (s : Cpu) (h : ScopedEntry base s) :
    canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true := by
  rcases h with ⟨_, running, _, _, _, _, _, _, _, _, disjoint, _, target⟩
  rw [body_preserves_return s running disjoint]
  exact target

theorem reference_guarantee : ReferenceGuarantee := by
  intro base s value bound h input
  rw [show final base s = execute s from replay_from_entry base s h.1 h.2.1]
  exact whole_call_reference s value bound h.2.1 input (entry_target base s h)

theorem frame_guarantee : FrameGuarantee := by
  intro base s h a d0 d1
  rw [show final base s = execute s from replay_from_entry base s h.1 h.2.1]
  exact whole_call_frame s a h.2.1 (entry_target base s h) d0 d1

theorem call_guarantee : CallGuarantee := by
  intro base s h
  have effect := whole_call s h.2.1 (entry_target base s h)
  have continuation : (execute s).rip = s.mem.readSize .q s.regs.rsp := by
    rcases h with ⟨_, running, _, _, _, _, _, _, _, _, disjoint, _, target⟩
    exact whole_call_disjoint s running disjoint target
  rw [show final base s = execute s from replay_from_entry base s h.1 h.2.1]
  exact ⟨effect.2.2.2.2.2, continuation, effect.2.2.2.2.1⟩

theorem public_trace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ _ _ eq
  rcases eq with ⟨rfl, h1, h2, h3⟩
  simp [observations, h1, h2, h3]

theorem coverage : Coverage := by unfold Coverage; decide +kernel

theorem execution : Execution := by
  intro base s h
  exact replay_from_entry base s h.1 h.2.1

theorem equal : EqualExpected := by
  exact {
    referenceStatus := call_guarantee
    sufficientCapacity := frame_guarantee
    referenceOutput := reference_guarantee
    priorContentsIndependent := reference_guarantee
    rollback := call_guarantee
    commitPropagation := reference_guarantee
    memoryBounds := frame_guarantee
    resourceOwnership := frame_guarantee
    lifetime := frame_guarantee
    noBorrowedPendingAccess := frame_guarantee
    cancellationSafety := frame_guarantee
    noDoubleRelease := frame_guarantee
    transferredObligations := frame_guarantee
    calleePreconditions := call_guarantee
    callingConvention := call_guarantee
    concurrency := frame_guarantee
    memoryOrdering := execution
    terminationAndBounds := execution
    progressAssumptions := execution
    confidentialityClassification := public_trace
    publicControlAndAddresses := public_trace
    callerConfidentialityObligations := public_trace
    timingModel := coverage
    permittedDisclosure := reference_guarantee
    otherTimingClaims := coverage
    interactionReference := frame_guarantee
    effectPaths := frame_guarantee
    queuedOwnership := frame_guarantee
    integrationClaims := call_guarantee
  }

end Quic.Vput2.X86_64
