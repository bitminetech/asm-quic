import Expected.QuicRangesAddBaseline
import Proofs.QuicRangesAddOrder

namespace Quic.RangesAdd.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile LoadPreserved)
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

end Quic.RangesAdd.Registered
