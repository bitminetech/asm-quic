import Expected.QuicInitialKeysX86_64Registered
import Proofs.QuicInitialKeysRegistered
import Proofs.QuicInitialKeysX86Equal

noncomputable section
namespace Quic.InitialKeys.X86_64
open Quic.Baseline Quic.InitialKeys.Registered
open Quic.TlsHash.X86_64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold PlacementOK
    cases os <;> decide +kernel
  · intro slide
    have actual : Targets (registered os) 0 := by
      unfold Targets
      cases os <;> decide +kernel
    simp [Targets] at actual
    unfold Targets
    rw [← actual]
    simp only [registered,childPC]
    ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change X86.Cpu at s
      change Entry (platform os) base s ∧ Grants (platform os) base s at e
      change (count s) < 2^64
      unfold count
      exact BitVec.isLt _
    · intro n
      change (if n ≤ 20 then 25 + 784192 else 21) ≤ 786000
      split <;> decide
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact equal (platform os)

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.InitialKeys.X86_64
