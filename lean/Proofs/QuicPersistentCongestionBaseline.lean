import Proofs.QuicPersistentCongestionLinked
import Proofs.QuicPersistentCongestionObservations
import Proofs.QuicPersistentCongestionDeterminism
import Proofs.QuicPersistentCongestionArithmetic

namespace Quic.PersistentCongestion.Baseline

open Quic.Put24.Contract (Profile)
open Quic.RISCV64.WordRAM Quic.RISCV64.LinuxRAM

private theorem x86_capacity : X86Capacity := by
  intro base s h
  exact ⟨⟨h.code,h.state,h.span,fun _ => h.retSlot⟩,
    h.separateCode,h.separateSpan,fun _ => h.separateRet⟩

private theorem arm_capacity : ARMCapacity := by
  intro base s h
  exact ⟨⟨h.code,h.state,h.span,(fun h => nomatch h)⟩, h.separateCode,h.separateSpan,fun h => nomatch h⟩

private theorem rv_capacity : RVCapacity := by
  intro e
  exact ⟨⟨e.codeExtent,e.stateExtent,e.spanExtent,(fun h => nomatch h)⟩, e.separateCode,e.separateSpan,fun h => nomatch h⟩

private theorem rv_frame : RVFrame := by
  intro e t memory addr unaffected
  rw [memory, RISCV64.referenceMemory]
  split
  · rw [patchWord_outside _ _ _ _ (fun i hi equal => ?_),
      patchWord_outside _ _ _ _ (fun i hi equal => ?_),
      patchWord_outside _ _ _ _ (fun i hi equal => ?_)]
    all_goals
      first
      | exact unaffected 0x8d8 (by simp [RISCV64.WriteField]) ⟨i,hi,BitVec.eq_of_toNat_eq equal⟩
      | exact unaffected 0x8c8 (by simp [RISCV64.WriteField]) ⟨i,hi,BitVec.eq_of_toNat_eq equal⟩
      | exact unaffected 0x8b8 (by simp [RISCV64.WriteField]) ⟨i,hi,BitVec.eq_of_toNat_eq equal⟩
  · rfl

private theorem x86_result : X86Result := by
  intro base s t entry run
  obtain ⟨u,canonical,mem,abi,_⟩ := X86_64.observes base s entry
  rw [(x86_deterministic base s _ _ t u run canonical rfl).2]
  exact ⟨mem,abi⟩

private theorem arm_result : ARMResult := by
  intro base s t entry run
  obtain ⟨u,canonical,mem,abi,_⟩ := ARM64.observes base s entry
  rw [(arm_deterministic base s _ _ t u run canonical rfl).2]
  exact ⟨mem,abi⟩

private theorem rv_result : RVResult := by
  intro e t run
  obtain ⟨u,canonical,mem,abi,_⟩ := RISCV64.observes e
  rw [(rv_deterministic e.base e.initial _ _ t u run canonical rfl).2]
  exact ⟨mem,abi⟩

private theorem x86_rollback : X86Rollback := by
  intro base s t entry run noCommit
  simpa only [X86_64.referenceMemory, if_neg noCommit] using (x86_result base s t entry run).1

private theorem arm_rollback : ARMRollback := by
  intro base s t entry run noCommit
  simpa only [ARM64.referenceMemory, if_neg noCommit] using (arm_result base s t entry run).1

private theorem rv_rollback : RVRollback := by
  intro e t run noCommit
  simpa only [RISCV64.referenceMemory, if_neg noCommit] using (rv_result e t run).1

private theorem x86_effects : X86Effects := by
  intro off present
  change off ∈ [0,7,10,14,16,20,26,28,33,40,42,49,51,54,57,59,62,64,67,69,76,87,98,105,107] at present
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,trivial⟩

private theorem arm_effects : ARMEffects := by
  intro instr present
  simp only [ARM64.instructions, List.mem_cons, List.mem_nil_iff, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem rv_effects : RVEffects := by
  intro row present
  simp only [RISCV64.instructions, List.mem_cons, List.mem_nil_iff, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private def writesTaken (c : PublicControls) : Bool :=
  c.fitVariance && c.firstAddFits && c.secondAddFits && c.doubleFits && c.tripleFits && c.aboveDuration

private theorem compare_writes (s : RecoveryState) (span : Word) :
    writesTaken (controls s span) = decide (s.duration < span.toNat) := by
  rw [← arithmetic span s]
  simp only [writesTaken, controls, exceedsChecked, unsignedOverflow, carry]
  repeat' (split <;> simp_all [Bool.and_assoc])

private theorem observed_writes (isa : ISA) (a : Addresses) (c : PublicControls) :
    ((trace isa a c).filterMap fun event => event.2.2).map Prod.fst =
    if writesTaken c then [a.conn+0x8b8, a.conn+0x8c8, a.conn+0x8d8] else [] := by
  rcases c with ⟨variance,floor,sum,delay,double,triple,span⟩
  cases isa <;> cases variance <;> cases floor <;> cases sum <;> cases delay <;>
    cases double <;> cases triple <;> cases span <;> rfl

private theorem exact_writes : ExpectedWrites := by
  intro isa a s span
  rw [observed_writes, compare_writes]
  by_cases reacts : s.duration < span.toNat
  · simp [plannedWrites, reacts]
  · simp [plannedWrites, reacts]

private theorem registered (r : CoreClaims) (result : r.result) (capacity : r.capacity)
    (rollback : r.rollback) (frame : r.frame) (execution : r.execution)
    (determinism : r.deterministic) (effects : r.effects) (integration : r.integration) :
    Quic.Baseline.Equal (requirements r) where
  referenceStatus := result
  sufficientCapacity := ⟨capacity,execution⟩
  referenceOutput := ⟨result,frame⟩
  priorContentsIndependent := independent_writes
  rollback := rollback
  commitPropagation := ⟨result,exact_writes⟩
  memoryBounds := footprint
  resourceOwnership := ⟨capacity,leases⟩
  lifetime := ⟨execution,effects⟩
  noBorrowedPendingAccess := effects
  cancellationSafety := effects
  noDoubleRelease := effects
  transferredObligations := effects
  calleePreconditions := ⟨capacity,integration⟩
  callingConvention := ⟨result,integration⟩
  concurrency := concurrency
  memoryOrdering := ⟨effects,concurrency⟩
  terminationAndBounds := ⟨execution,determinism⟩
  progressAssumptions := ⟨capacity,execution⟩
  confidentialityClassification := public_trace
  publicControlAndAddresses := public_trace
  callerConfidentialityObligations := public_trace
  timingModel := public_timing
  permittedDisclosure := public_trace
  otherTimingClaims := public_timing
  interactionReference := effects
  effectPaths := ⟨effects,exact_writes⟩
  queuedOwnership := effects
  integrationClaims := integration

private theorem x86_registered (p : Profile) (linked : Linked.X86Expected p) :
    Quic.Baseline.Equal (requirements (x86Claims p)) :=
  registered (x86Claims p) x86_result x86_capacity x86_rollback X86_64.byte_frame X86_64.observes
    x86_deterministic x86_effects linked

private theorem arm_registered (p : Profile) (linked : Linked.ARMExpected p) :
    Quic.Baseline.Equal (requirements (armClaims p)) :=
  registered (armClaims p) arm_result arm_capacity arm_rollback ARM64.byte_frame ARM64.observes
    arm_deterministic arm_effects linked

theorem linux_x86_equal : LinuxX86Expected := x86_registered _ Linked.linux_x86
theorem windows_x86_equal : WindowsX86Expected := x86_registered _ Linked.windows_x86
theorem macos_x86_equal : MacosX86Expected := x86_registered _ Linked.macos_x86
theorem linux_arm_equal : LinuxARMExpected := arm_registered _ Linked.linux_arm
theorem windows_arm_equal : WindowsARMExpected := arm_registered _ Linked.windows_arm
theorem macos_arm_equal : MacosARMExpected := arm_registered _ Linked.macos_arm
theorem linux_rv_equal : LinuxRVExpected :=
  registered rvClaims rv_result rv_capacity rv_rollback rv_frame RISCV64.observes
    rv_deterministic rv_effects Linked.linux_rv

end Quic.PersistentCongestion.Baseline
