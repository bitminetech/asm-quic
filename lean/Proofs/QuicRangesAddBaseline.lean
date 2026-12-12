import Expected.QuicRangesAddBaseline
import Proofs.QuicRangesAddOrder
import Proofs.QuicRangesAddDeterministic

namespace Quic.RangesAdd.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)
open Quic.CrxTouches.Registered (Obs)

private theorem loaded (profile : Profile) : LoadPreserved profile := by
  intro load
  rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
  simp only [BitVec.add_assoc]
  rw [BitVec.add_comm load.slide]

attribute [local irreducible] reference plan

set_option maxHeartbeats 1000000 in
/-- Assemble all baseline obligations from a machine model's functional and trace refinements. -/
theorem baseline {profile : Profile} (m : Model profile)
    (status : Completed m fun load c _ t => m.status t = (result m load c).1.toBitVec)
    (output : MatchOutput m)
    (abi : Completed m fun load c _ t => m.abi load c t)
    (bounded : Terminates m)
    (safeTrace : AllRuns m fun load c trace _ =>
      ∀ o ∈ trace, safe profile m.image (m.before c) (m.layout load c) o.fetch ∧
        ∀ e ∈ o.data, safe profile m.image (m.before c) (m.layout load c) e)
    (trace : Paired m fun _ _ a _ _ b _ => a = b)
    (internal : AllRuns m fun _ _ trace _ => trace.flatMap Obs.effects = []) :
    Equal (requirements m) := by
  have rollback : Rollback m := by
    intro load c a s entered run done failed
    rw [output load c a s entered run done]
    apply reference_rollback
    intro h
    apply failed
    rw [status load c a s entered run done]
    exact congrArg UInt64.toBitVec h
  have validOutput : ValidOutput m := by
    intro load c a s entered run done succeeded
    rw [output load c a s entered run done]
    apply reference_valid_output
    · exact entered.2.activeOrder
    · apply UInt64.eq_of_toBitVec_eq
      exact (status load c a s entered run done).symm.trans succeeded
  have fits : (requirements m).sufficientCapacity := by
    intro load c a s entered run done rejected
    apply UInt64.eq_of_toBitVec_eq
    exact (status load c a s entered run done).symm.trans rejected
  have footprint : MemorySafe m := by
    refine ⟨safeTrace, ?_⟩
    intro load c a s entered run done p outside
    rw [output load c a s entered run done]
    let layout := m.layout load c
    let req := requestAt (m.before c) layout.request.toNat
    by_cases supported : RangesRemove.supportedCapacity req.capacity
    · apply reference_frame
      have bytes : listBytes (m.before c) layout = RangesRemove.listSize req.capacity := by
        unfold listBytes
        exact if_pos supported
      change p < layout.list.toNat ∨ layout.list.toNat + listBytes (m.before c) layout ≤ p at outside
      rwa [bytes] at outside
    · have invalid : (req.capacity ≠ 4 ∧ req.capacity ≠ 6) := by
        change ¬ (req.capacity = 4 ∨ req.capacity = 6) at supported
        exact ⟨fun h => supported (.inl h), fun h => supported (.inr h)⟩
      have noWrite : (reference (m.before c) layout.list.toNat layout.request.toNat).2 = m.before c := by
        have reject : (req.capacity ≠ 4 ∧ req.capacity ≠ 6) ∨
            req.capacity < (active (m.before c) layout.list.toNat).length ∨
            req.incoming.stop < req.incoming.start := .inl invalid
        unfold reference plan
        rw [show requestAt (m.before c) layout.request.toNat = req from rfl, if_pos reject]
      exact congrFun noWrite p
  have publicOutput : PublicOutput m := by
    intro load other c d a b s t entered entered' layout publics run run' done done'
    rw [status load c a s entered run done, status other d b t entered' run' done',
      output load c a s entered run done, output other d b t entered' run' done']
    have same := reference_public (m.before c) (m.before d)
      (m.layout load c).list.toNat (m.layout load c).request.toNat publics.1 publics.2.1 publics.2.2
    unfold result
    rw [← layout]
    exact ⟨congrArg UInt64.toBitVec same.1, same.2.1.symm, same.2.2⟩
  have time : (requirements m).timingModel := by
    intro load other c d a b s t entered entered' layout key run run' done done' cst f
    rw [trace load other c d a b s t entered entered' layout key run run' done done']
  exact
    { referenceStatus := status
      sufficientCapacity := fits
      referenceOutput := ⟨output, validOutput⟩
      priorContentsIndependent := publicOutput
      rollback := rollback
      commitPropagation := ⟨output, rollback⟩
      memoryBounds := footprint
      resourceOwnership := ⟨footprint, internal⟩
      lifetime := ⟨bounded, internal⟩
      noBorrowedPendingAccess := internal
      cancellationSafety := internal
      noDoubleRelease := internal
      transferredObligations := internal
      calleePreconditions := internal
      callingConvention := ⟨loaded profile, abi⟩
      concurrency := ⟨footprint, internal⟩
      memoryOrdering := internal
      terminationAndBounds := bounded
      progressAssumptions := ⟨bounded, internal⟩
      confidentialityClassification := ⟨output, publicOutput⟩
      publicControlAndAddresses := trace
      callerConfidentialityObligations := trace
      timingModel := time
      permittedDisclosure := ⟨output, publicOutput⟩
      otherTimingClaims := time
      interactionReference := internal
      effectPaths := ⟨rollback, internal⟩
      queuedOwnership := internal
      integrationClaims := internal }

/-- A bounded canonical run suffices when the registered step is deterministic and
cannot step past completion. The paired obligation still compares different public-equal entries. -/
theorem baseline_of_canonical {profile : Profile} (m : Model profile)
    (deterministic : ∀ (load : Load profile) c {s t u a b},
      m.step load c s a t → m.step load c s b u → a = b ∧ t = u)
    (terminal : ∀ (load : Load profile) c s, m.complete load c s →
      ∀ o t, ¬ m.step load c s o t)
    (canonical : ∀ load c, Entered m load c → ∃ trace t,
      Runs m load c trace t ∧ m.complete load c t ∧ trace.length ≤ m.bound ∧
      m.status t = (result m load c).1.toBitVec ∧ m.after c t = (result m load c).2 ∧
      m.abi load c t ∧ (∀ o ∈ trace, safe profile m.image (m.before c) (m.layout load c) o.fetch ∧
        ∀ e ∈ o.data, safe profile m.image (m.before c) (m.layout load c) e) ∧
      trace.flatMap Obs.effects = [])
    (paired : Paired m fun _ _ a _ _ b _ => a = b) :
    Equal (requirements m) := by
  have completed : Completed m fun load c _ t => m.status t = (result m load c).1.toBitVec ∧
      m.after c t = (result m load c).2 ∧ m.abi load c t := by
    intro load c trace t entered runs done
    obtain ⟨full, u, fullRun, fullDone, _, status, output, abi, _, _⟩ := canonical load c entered
    have eq := (complete_unique (step := m.step load c) (done := m.complete load c)
      (deterministic load c) (terminal load c) runs done fullRun fullDone).2
    exact eq ▸ ⟨status, output, abi⟩
  have allPrefixes : AllRuns m fun load c trace _ => trace.length ≤ m.bound ∧
        (∀ o ∈ trace, safe profile m.image (m.before c) (m.layout load c) o.fetch ∧
          ∀ e ∈ o.data, safe profile m.image (m.before c) (m.layout load c) e) ∧
        trace.flatMap Obs.effects = [] := by
    intro load c trace t entered runs
    obtain ⟨full, u, fullRun, fullDone, bound, _, _, _, safe, effects⟩ := canonical load c entered
    obtain ⟨tail, eq, _⟩ := prefix_of_complete (step := m.step load c) (done := m.complete load c)
      (deterministic load c) (terminal load c) fullRun fullDone runs
    rw [eq] at bound safe effects
    refine ⟨?_, fun o ho => safe o (List.mem_append_left tail ho), ?_⟩
    · simp only [List.length_append] at bound
      omega
    · rw [List.flatMap_append] at effects
      exact (List.append_eq_nil_iff.mp effects).1
  refine baseline m ?_ ?_ ?_ ?_ ?_ paired ?_
  · intro load c trace t entered runs done
    exact (completed load c trace t entered runs done).1
  · intro load c trace t entered runs done
    exact (completed load c trace t entered runs done).2.1
  · intro load c trace t entered runs done
    exact (completed load c trace t entered runs done).2.2
  · refine ⟨?_, fun load c trace t entered runs => (allPrefixes load c trace t entered runs).1⟩
    intro load c entered
    obtain ⟨trace, t, runs, done, _⟩ := canonical load c entered
    exact ⟨trace, t, runs, done⟩
  · intro load c trace t entered runs
    exact (allPrefixes load c trace t entered runs).2.1
  · intro load c trace t entered runs
    exact (allPrefixes load c trace t entered runs).2.2

end Quic.RangesAdd.Registered
