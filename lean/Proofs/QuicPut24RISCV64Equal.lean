import Requirements.QuicPut24RISCV64Equal
import Proofs.QuicPut24RISCV64Entry

noncomputable section
namespace Quic.Put24.RISCV64Entry
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.RISCV64 Quic.RISCV64.LinuxRAM

/-- PC read from an actually executed successful retirement prefix. -/
def observedPC (steps : Nat) (s : Machine) : Option Address :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? .PC
  | _ => none

def modeledPCs (c : Context) : List (Option Address) :=
  [observedPC 0 c.state, observedPC 1 c.state, observedPC 2 c.state, observedPC 3 c.state,
   observedPC 4 c.state, observedPC 5 c.state, observedPC 6 c.state, observedPC 7 c.state]

theorem modeled_pcs_from_entry (c : Context) : modeledPCs c =
    [some c.pc, some (c.pc + 2), some (c.pc + 6), some (c.pc + 10),
     some (c.pc + 14), some (c.pc + 18), some (c.pc + 22), some (c.pc + 24)] := by
  have p0 : (retireSteps 0).run c.state = .ok true c.state := rfl
  have p1 := (first_steps c.entry).1
  have p2 := (first_steps c.entry).2
  have ps := later_prefixes c.entry
  simp only [modeledPCs, observedPC, p0, p1, p2, ps.1, ps.2.1, ps.2.2.1,
    ps.2.2.2.1, ps.2.2.2.2.1, c.entry.pcReg]
  have pcPut (s : Machine) (pc : Address) :
      (Quic.Put24.RISCV64.put s .PC pc).regs.get? .PC = some pc := read_put s .PC pc
  simp only [afterLoad, afterShift16, afterStore0, afterShift8, afterStore1, afterStore2, afterZero, pcPut]

/-- Operand registers read from successful pre-instruction states. -/
def observedReg (steps : Nat) (s : Machine) (r : Register) : Option (RegisterType r) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? r
  | _ => none

def modeledDataAddresses (c : Context) : List (Option Address) :=
  [observedReg 0 c.state .x10, observedReg 2 c.state .x11,
   (observedReg 4 c.state .x11).map (· + 1),
   (observedReg 5 c.state .x11).map (· + 2)]

theorem modeled_data_addresses_from_entry (c : Context) : modeledDataAddresses c =
    [some c.input, some c.output, some (c.output + 1), some (c.output + 2)] := by
  have p0 : (retireSteps 0).run c.state = .ok true c.state := rfl
  have p2 := (first_steps c.entry).2
  have ps := later_prefixes c.entry
  have dest2 := after_shift_destination c.state c.pc (value c) c.output c.entry.outputReg
  have dest3 := after_store0_destination c.state c.pc (value c) c.physical0 c.output c.entry.outputReg
  have dest4 : (afterShift8 c.state c.pc (value c) c.physical0).regs.get? .x11 = some c.output := by
    rw [after_shift8_register _ _ _ _ .x11 (by decide) (by decide) (by decide)]
    exact dest3
  have dest5 : (afterStore1 c.state c.pc (value c) c.physical0 c.physical1).regs.get? .x11 = some c.output := by
    rw [after_store1_register _ _ _ _ _ .x11 (by decide) (by decide)]
    exact dest4
  dsimp only [value] at dest2 dest4 dest5
  simp only [modeledDataAddresses, observedReg, p0, p2, ps.2.1, ps.2.2.1,
    c.entry.inputReg, dest2, dest4, dest5, Option.map_some]

theorem modeled_public_trace (a b : Context) (eq : PublicEquivalent a b) :
    modeledPCs a = modeledPCs b ∧ modeledDataAddresses a = modeledDataAddresses b := by
  rcases eq with ⟨hpc, hi, ho⟩
  constructor
  · rw [modeled_pcs_from_entry a, modeled_pcs_from_entry b, hpc]
  · rw [modeled_data_addresses_from_entry a, modeled_data_addresses_from_entry b, hi, ho]

theorem execution : Execution := by
  intro c
  exact whole_call c.entry

theorem reference_guarantee : ReferenceGuarantee := by
  intro c
  have result := after_return_reference c.state c.pc c.physical0 c.physical1 c.physical2 c.target
    (UInt64.ofBitVec (value c)) c.entry.physicalDistinct01 c.entry.physicalDistinct02 c.entry.physicalDistinct12
  simpa [outputBytes, final] using result

theorem prior_independent : PriorIndependent := by
  intro a b same
  rw [reference_guarantee a, reference_guarantee b, same]

theorem frame_guarantee : FrameGuarantee := by
  intro c index h0 h1 h2
  exact after_return_frame c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target index h0 h1 h2

theorem call_guarantee : CallGuarantee := by
  intro c
  exact ⟨after_return_status c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target,
    after_return_pc c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target,
    after_return_register_frame c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target⟩

theorem public_trace : PublicTrace := by
  intro a b eq
  rcases eq with ⟨hpc, hi, ho⟩
  simp [observations, hpc, hi, ho]

theorem coverage : Coverage := by unfold Coverage; decide +kernel

theorem equal : EqualExpected := by
  exact {
    referenceStatus := call_guarantee
    sufficientCapacity := frame_guarantee
    referenceOutput := reference_guarantee
    priorContentsIndependent := prior_independent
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

end Quic.Put24.RISCV64Entry
