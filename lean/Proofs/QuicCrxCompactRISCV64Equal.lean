import Proofs.QuicCrxCompactRISCV64Effects
import Proofs.QuicCrxCompactRISCV64Observation
import Proofs.QuicCrxCompactRISCV64Trace

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


open Quic.Reference.CrxCompact

theorem completedFacts (entry : Entered machine l s) (run : Chain (machine.step l) s trace t)
    (complete : machine.complete l t) :
    trace = completeTrace l s ∧ (machine.status t, machine.byte t) = result machine l s ∧
      machine.abi l s t := (allPaths entry run).2.2 complete

theorem statusMatches :
    Completed machine (fun l s _ t => machine.status t = (result machine l s).1) :=
  fun _ _ _ _ entry run done => congrArg Prod.fst (completedFacts entry run done).2.1

theorem enoughCapacity : Completed machine fun l s _ t =>
    endOf (Quic.CrxCompact.decode (machine.byte s) (key l s).space (key l s).block).ranges ≤ capacity →
      machine.status t ≠ 1 := by
  intro l s trace t entry run done room
  rw [statusMatches l s trace t entry run done]
  unfold result
  rw [Format.expectedStatus]
  change BitVec.ofNat 64 (status (inputState l s)) ≠ 1
  change endOf (inputState l s).ranges ≤ capacity at room
  unfold status
  split
  · decide
  · rw [if_neg (Nat.not_lt.mpr room)]
    decide

theorem referenceOutput : MatchState machine :=
  fun _ _ _ _ entry run done => congrArg Prod.snd (completedFacts entry run done).2.1

theorem rollbackMatches :
    Completed machine (fun _ s _ t => machine.status t ≠ 0 →
      machine.byte t = machine.byte s) := by
  intro l s trace t entry run done rejected
  have status := statusMatches l s trace t entry run done
  have output := referenceOutput l s trace t entry run done
  rw [output]
  apply expectedRollback (k := key l s)
  intro good
  dsimp only at status
  unfold result at status
  rw [Format.expectedStatus] at status
  change machine.status t = BitVec.ofNat 64
    (Quic.Reference.CrxCompact.status (Quic.CrxCompact.decode (liveByte s s.machine) (key l s).space (key l s).block)) at status
  have code : Quic.Reference.CrxCompact.status (Quic.CrxCompact.decode (liveByte s s.machine) (key l s).space (key l s).block) = 0 := good.1
  rw [code] at status
  exact rejected status

theorem matchingFrame : Frame machine := by
  intro l s trace t entry run done addr k head slots bytes
  have output := referenceOutput l s trace t entry run done
  rw [output]
  by_cases count : (countWord l s).toNat ≤ 4
  · exact frameExpected entry count addr head slots bytes
  · rw [excessiveCountExpected (Nat.lt_of_not_ge count)]
    rfl

theorem publicResults : PublicIndependent machine := by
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
  by_cases count : (countWord l s).toNat ≤ 4
  · refine ⟨?_, expectedPublic entry agree count⟩
    have eq := publicStatus (publicDecode pub count)
    unfold result
    rw [Format.expectedStatus, Format.expectedStatus]
    exact congrArg (BitVec.ofNat 64) eq
  · rw [excessiveCountExpected (Nat.lt_of_not_ge count),
      excessiveCountExpected (l := l') (s := s') (by rw [← pub.count]; exact Nat.lt_of_not_ge count)]
    exact ⟨rfl, agree.2⟩

theorem publicTrace : Paired machine (fun _ _ a _ b _ => a = b) := by
  intro l l' s s' a b t t' entry entry' agree run run' done done'
  rw [(completedFacts entry run done).1, (completedFacts entry' run' done').1]
  exact canonicalTracePublic entry entry' agree

theorem timingMatches :
    Paired machine (fun _ _ a _ b _ => ∀ c f, duration c f a = duration c f b) := by
  intro l l' s s' a b t t' entry entry' agree run run' done done' c f
  rw [publicTrace l l' s s' a b t t' entry entry' agree run run' done done']

theorem terminates : Terminates machine := by
  constructor
  · intro l s entry
    obtain ⟨⟨t,run,done,_⟩,_⟩ := canonical entry
    exact ⟨completeTrace l s, t,run,done⟩
  · exact fun _ _ _ _ entry run => (allPaths entry run).2.1

theorem equal : Baseline.Equal (requirements machine) := by
  have footprint : Frame machine ∧
      AllRuns machine (fun l s trace _ =>
        ∀ o ∈ trace, Safe .linuxRV machine.image (machine.byte s) (key l s) o) :=
    ⟨matchingFrame, fun _ _ _ _ entry run o mem => (allPaths entry run).1 o mem⟩
  have abi : Completed machine (fun l s _ t => machine.abi l s t) :=
    fun _ _ _ _ entry run done => (completedFacts entry run done).2.2
  have output := referenceOutput
  have independent := publicResults
  have noAction := noEffects
  have finite := terminates
  have rollback := rollbackMatches
  have trace := publicTrace
  have timing := timingMatches
  exact {
    referenceStatus := statusMatches
    sufficientCapacity := enoughCapacity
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

theorem linuxEqual : LinuxExpected := equal

end Quic.CrxCompact.RISCV64
