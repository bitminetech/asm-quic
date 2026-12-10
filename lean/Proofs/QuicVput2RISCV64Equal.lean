import Requirements.QuicVput2RISCV64Equal
import Proofs.QuicVput2RISCV64

set_option maxHeartbeats 1200000

noncomputable section
namespace Quic.Vput2.RISCV64Entry
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Vput2.RISCV64 Quic.RISCV64.LinuxRAM

def outputMemory (s : Machine) (a b value : BitVec 64) : Machine :=
  patchRAM (patchRAM s a (((value >>> 8).truncate 8) ||| 64#8)) b (value.truncate 8)

theorem output_memory_frame (s : Machine) (a b value : BitVec 64) (index : Nat)
    (ha : index ≠ a.toNat) (hb : index ≠ b.toNat) :
    (outputMemory s a b value).mem[index]? = s.mem[index]? := by
  unfold outputMemory
  rw [patchRAM_outside _ _ _ _ hb, patchRAM_outside _ _ _ _ ha]

theorem output_memory_values (s : Machine) (a b value : BitVec 64) (ab : a ≠ b) :
    (outputMemory s a b value).mem[a.toNat]? = some (((value >>> 8).truncate 8) ||| 64#8) ∧
    (outputMemory s a b value).mem[b.toNat]? = some (value.truncate 8) := by
  have ab' : a.toNat ≠ b.toNat := fun h => ab (BitVec.eq_of_toNat_eq h)
  unfold outputMemory
  constructor
  · rw [patchRAM_outside _ _ _ _ ab', patchRAM_at]
  · exact patchRAM_at _ _ _

/-- Observations are read from actual successful retirement prefixes. -/
def observedPC (steps : Nat) (s : Machine) : Option Address :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? .PC
  | _ => none

def modeledPCs (c : Context) : List (Option Address) :=
  [observedPC 0 c.state, observedPC 1 c.state, observedPC 2 c.state, observedPC 3 c.state,
   observedPC 4 c.state, observedPC 5 c.state, observedPC 6 c.state]

theorem modeled_pcs_from_entry (c : Context) : modeledPCs c =
    [some c.pc, some (c.pc + 2), some (c.pc + 6), some (c.pc + 10),
     some (c.pc + 14), some (c.pc + 18), some (c.pc + 20)] := by
  have p0 : (retireSteps 0).run c.state = .ok true c.state := rfl
  have p1 := (first_steps c.entry).1
  have p2 := (first_steps c.entry).2
  have p3 := third_step c.entry
  have p4 := fourth_step c.entry
  have p5 := fifth_step c.entry
  have p6 := sixth_step c.entry
  simp only [modeledPCs, observedPC, p0, p1, p2, p3, p4, p5, p6, c.entry.pcReg]
  have pcPut (s : Machine) (pc : Address) :
      (Quic.Vput2.RISCV64.put s .PC pc).regs.get? .PC = some pc := read_put s .PC pc
  simp only [afterLoad, afterShift8, afterOri, afterStore0, afterStore1, afterZero, pcPut]

def observedReg (steps : Nat) (s : Machine) (r : Register) : Option (RegisterType r) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? r
  | _ => none

def modeledDataAddresses (c : Context) : List (Option Address) :=
  [observedReg 0 c.state .x10, observedReg 3 c.state .x11,
   (observedReg 4 c.state .x11).map (· + 1)]

theorem modeled_data_addresses_from_entry (c : Context) : modeledDataAddresses c =
    [some c.input, some c.output, some (c.output + 1)] := by
  have p0 : (retireSteps 0).run c.state = .ok true c.state := rfl
  have p3 := third_step c.entry
  have p4 := fourth_step c.entry
  have dest3 := destination_after_ori c.state c.pc (value c) c.output c.entry.outputReg
  have dest4 : (afterStore0 c.state c.pc (value c) c.physical0).regs.get? .x11 = some c.output :=
    (register_after_store0 c.state c.pc (value c) c.physical0 .x11 (by decide) (by decide)).trans dest3
  dsimp only [value] at dest3 dest4
  simp only [modeledDataAddresses, observedReg, p0, p3, p4, c.entry.inputReg, dest3, dest4, Option.map_some]

theorem modeled_public_trace (a b : Context) (eq : PublicEquivalent a b) :
    modeledPCs a = modeledPCs b ∧ modeledDataAddresses a = modeledDataAddresses b := by
  rcases eq with ⟨hpc, hi, ho⟩
  constructor
  · rw [modeled_pcs_from_entry a, modeled_pcs_from_entry b, hpc]
  · rw [modeled_data_addresses_from_entry a, modeled_data_addresses_from_entry b, hi, ho]

theorem execution : Execution := by
  intro c
  exact seventh_step c.entry

theorem reference_guarantee : ReferenceGuarantee := by
  intro c
  have result := output_memory_values c.state c.physical0 c.physical1 (value c) c.entry.physicalDistinct01
  change (outputMemory c.state c.physical0 c.physical1 (value c)).mem[c.physical0.toNat]?.getD 0 ::
    [(outputMemory c.state c.physical0 c.physical1 (value c)).mem[c.physical1.toNat]?.getD 0] = _
  rw [result.1, result.2]
  simp only [Option.getD_some]
  exact (Quic.Vput2.reference_bits _ _).symm

theorem prior_independent : PriorIndependent := by
  intro a b same
  have ra := output_memory_values a.state a.physical0 a.physical1 (value a) a.entry.physicalDistinct01
  have rb := output_memory_values b.state b.physical0 b.physical1 (value b) b.entry.physicalDistinct01
  change [(outputMemory a.state a.physical0 a.physical1 (value a)).mem[a.physical0.toNat]?.getD 0,
    (outputMemory a.state a.physical0 a.physical1 (value a)).mem[a.physical1.toNat]?.getD 0] =
    [(outputMemory b.state b.physical0 b.physical1 (value b)).mem[b.physical0.toNat]?.getD 0,
    (outputMemory b.state b.physical0 b.physical1 (value b)).mem[b.physical1.toNat]?.getD 0]
  rw [ra.1, ra.2, rb.1, rb.2, same]

theorem frame_guarantee : FrameGuarantee := by
  intro c index h0 h1
  change (outputMemory c.state c.physical0 c.physical1 (value c)).mem[index]? = _
  exact output_memory_frame c.state c.physical0 c.physical1 (value c) index h0 h1

theorem call_guarantee : CallGuarantee := by
  intro c
  constructor
  · change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
      (Quic.RISCV64.LinuxRAM.put (afterZero c.state c.pc (value c) c.physical0 c.physical1)
        .nextPC (c.pc + 22)) .nextPC c.target) .PC c.target).regs.get? .x10 = some 0
    erw [read_put_other _ .PC .x10 _ (by decide), read_put_other _ .nextPC .x10 _ (by decide),
      read_put_other _ .nextPC .x10 _ (by decide)]
    change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
      (Quic.RISCV64.LinuxRAM.put (afterStore1 c.state c.pc (value c) c.physical0 c.physical1)
        .nextPC (c.pc + 20)) .x10 0) .PC (c.pc + 20)).regs.get? .x10 = some 0
    rw [read_put_other _ .PC .x10 _ (by decide)]
    exact read_put _ .x10 _
  constructor
  · exact read_put _ .PC _
  · intro reg notPC notNext notX13 notX10 notX12
    have other (m : Machine) (r q : Register) (v : RegisterType r) (neq : q ≠ r) :
        (Quic.Vput2.RISCV64.put m r v).regs.get? q = m.regs.get? q := read_put_other m r q v neq
    simp [final, afterReturn, afterZero, afterStore1, afterStore0, afterOri, afterShift8,
      afterLoad, other, patchRAM, notPC, notNext, notX13, notX10, notX12]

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

end Quic.Vput2.RISCV64Entry
