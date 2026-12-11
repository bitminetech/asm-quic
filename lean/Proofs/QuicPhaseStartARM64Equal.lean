import Proofs.QuicPhaseStartARM64Suffix
import Proofs.QuicPhaseStartArithmetic
import Proofs.QuicPTOPeriodUncappedARM64Equal

namespace Quic.PhaseStart.ARM64
open Quic.CloseTimer (checkedDeadline checkedAdd)

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

theorem equal (base : Word) : WholeExpected base := by
  intro s e
  obtain ⟨initial, prep⟩ := prepared base s e
  obtain ⟨resumed, history, memory, normal, steps⟩ :=
    Quic.PTOPeriodUncapped.ARM64.equal (ptoBase base) initial prep.callEntry
  have atContinuation := normal.1.trans prep.link
  have sp := normal.2.1.trans prep.stack
  have status : ptr resumed 0 = (Quic.PTOPeriodUncapped.result (ptoInputs s)).1 := by
    rw [normal.2.2.2.1, prep.inputs]
  have resumedMemory : resumed.mem = throughCallMemory s := by
    rw [memory]
    unfold Quic.PTOPeriodUncapped.ARM64.referenceMemory throughCallMemory
    rw [prep.inputs, prep.memory, prep.output]
    cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 <;> rfl
  obtain ⟨final, suffix, pc, stack, alive, ok, fp, lr, regs, ambient, mem, tailSteps⟩ :=
    suffix_equal base s resumed e atContinuation sp normal.2.2.1 status resumedMemory
  refine ⟨initial, resumed, final, prep, history, suffix, pc, stack, alive, ok, fp, lr, ?_, ?_, ?_, ?_⟩
  · intro r low high
    exact (regs r low high).trans ((normal.2.2.2.2.1 r (by omega)).trans (prep.registers r low high))
  · have projection : (Quic.PTOPeriodUncapped.ARM64.ambient final).writeReg64 .sp s.sp =
        (Quic.PTOPeriodUncapped.ARM64.ambient resumed).writeReg64 .sp s.sp := by
      have eq := congrArg (fun st : State => st.writeReg64 .sp s.sp) ambient
      exact eq
    have useStack : (Quic.PTOPeriodUncapped.ARM64.ambient final).writeReg64 .sp s.sp =
        Quic.PTOPeriodUncapped.ARM64.ambient final := by
      simp [Quic.PTOPeriodUncapped.ARM64.ambient, State.writeReg64, stack]
    rw [← useStack, projection, normal.2.2.2.2.2, prep.ambient]
  · rw [mem]
    unfold finalMemory expectedMemory postPeriod reference
    have arith := arithmetic_equal (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count
    change checkedDeadline (snapshot s)
      (Quic.PTOPeriodUncapped.period 2 (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count).2 =
      deadline (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count at arith
    have deadlineEq : checkedDeadline (snapshot s) (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 =
        deadline (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count := arith
    rw [deadlineEq]
  · simp only [List.length_append, List.length_map, prefixTrace, List.length_cons, List.length_nil]
    omega

theorem linux_equal : LinkedExpected .linuxArm := by
  intro slide
  exact ⟨by simp only [Linked.sites, ptoBase]; bv_omega,
    by simp only [Linked.sites, continuation, addr]; bv_omega, equal _⟩

theorem macos_equal : LinkedExpected .macosArm := by
  intro slide
  exact ⟨by simp only [Linked.sites, ptoBase]; bv_omega,
    by simp only [Linked.sites, continuation, addr]; bv_omega, equal _⟩

theorem windows_equal : LinkedExpected .windowsArm := by
  intro slide
  exact ⟨by simp only [Linked.sites, ptoBase]; bv_omega,
    by simp only [Linked.sites, continuation, addr]; bv_omega, equal _⟩

end Quic.PhaseStart.ARM64
