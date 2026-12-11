import Proofs.QuicPhaseStartX86_64Call
import Proofs.QuicPhaseStartX86_64Suffix
import Proofs.QuicPhaseStartArithmetic

namespace Quic.PhaseStart.X86_64
open Quic.CloseTimer (checkedDeadline checkedAdd)
open X86
open Quic.PTOPeriodUncapped.X86_64 (address)

theorem equal (base : Word) : WholeExpected base := by
  intro s r w x e
  obtain ⟨initial, resumed, trace, front, call, schedule, _, atContinuation, sp, live, status,
    memory, nonvolatile, ambient, steps⟩ := through_call_equal base s r w x e
  obtain ⟨final, suffix, pc, stack, alive, ok, saved, amb, mem, tailSteps⟩ :=
    suffix_equal base s resumed r w x e atContinuation sp live status memory
  refine ⟨initial, resumed, final, front, call, suffix, pc, stack, alive, ok, saved.trans nonvolatile,
    amb.trans ambient, ?_, ?_⟩
  · have arith : checkedDeadline (snapshot s) (postPeriod s) =
        deadline (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count :=
      arithmetic_equal (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count
    let storeDeadline := fun v : Word => (throughCallMemory base s).writeSize .q
      (s.regs.rdi + previousUntilOffset) v
    have resolved : finalMemory base s = expectedMemory base s := by
      change storeDeadline (checkedDeadline (snapshot s) (postPeriod s)) =
        storeDeadline (deadline (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count)
      exact congrArg storeDeadline arith
    exact mem.trans resolved
  · rw [schedule] at steps
    rw [List.length_append]
    omega

theorem linux_equal : LinkedExpected .linuxX86 := by
  intro slide
  exact ⟨by simp only [Linked.sites, ptoBase]; bv_omega,
    by simp only [Linked.sites, continuation, address]; bv_omega, equal _⟩

theorem macos_equal : LinkedExpected .macosX86 := by
  intro slide
  exact ⟨by simp only [Linked.sites, ptoBase]; bv_omega,
    by simp only [Linked.sites, continuation, address]; bv_omega, equal _⟩

theorem windows_equal : LinkedExpected .windowsX86 := by
  intro slide
  exact ⟨by simp only [Linked.sites, ptoBase]; bv_omega,
    by simp only [Linked.sites, continuation, address]; bv_omega, equal _⟩

#print axioms Quic.PhaseStart.X86_64.equal
#print axioms Quic.PhaseStart.X86_64.linux_equal
#print axioms Quic.PhaseStart.X86_64.macos_equal
#print axioms Quic.PhaseStart.X86_64.windows_equal

end Quic.PhaseStart.X86_64
