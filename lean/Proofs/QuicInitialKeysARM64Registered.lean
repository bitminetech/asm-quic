import Expected.QuicInitialKeysARM64Registered
import Proofs.QuicInitialKeysRegistered
import Proofs.QuicInitialKeysARM64Equal

noncomputable section
namespace Quic.InitialKeys.ARM64
open Quic.Baseline Quic.InitialKeys.Registered
open Quic.TlsHash.ARM64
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
      change Arm64.State at s
      change Entry (platform os) base s ∧ Grants (platform os) base s at e
      change (count s) < 2^64
      unfold count
      exact BitVec.isLt _
    · intro n
      change (if n ≤ 20 then 24 + 411788 else 20) ≤ 786000
      split <;> decide
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact fun base => equal (platform os) base

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.InitialKeys.ARM64
