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
