import Proofs.QuicCloseTimerRISCV64Suffix
import Proofs.QuicCloseTimerArithmetic

namespace Quic.CloseTimer.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

theorem equal (base : Word) : WholeExpected base := by
  intro p c _ e ram
  obtain ⟨ctx, resumed, trace, first, call, _, _, _, assembled, frontSteps, pc, sp, status, mem, frame⟩ :=
    through_call_equal p c e ram
  obtain ⟨final, suffix, preserved, atCaller, ra, stack, ok, result, suffixSteps⟩ :=
    suffix_equal p c resumed e frame pc sp status mem
  refine ⟨ctx, resumed, final, first, call, suffix, preserved, atCaller, ra, stack, ok, ?_, ?_⟩
  · have arithmetic := arithmetic_equal (snapshot p c) (ptoInputs p c).smooth
      (ptoInputs p c).variance (ptoInputs p c).delay
    exact result.trans (congrArg (fun date => (finishMemory p c (throughCallMemory p c) date).mem) arithmetic)
  · rw [← assembled, List.length_append]
    omega

theorem linux_equal : LinuxExpected := by
  intro slide
  refine ⟨?_, ?_, equal _⟩
  · simp only [Linked.sites]
    bv_omega
  · simp only [Linked.sites, relativeAddress]
    bv_omega

#print axioms Quic.CloseTimer.RISCV64.suffix_equal
#print axioms Quic.CloseTimer.RISCV64.equal
#print axioms Quic.CloseTimer.RISCV64.linux_equal

end Quic.CloseTimer.RISCV64
