import Expected.QuicInitialInstallARM64Registered
import Proofs.QuicInitialInstallRegistered
import Proofs.QuicInitialInstallARM64Equal

noncomputable section
namespace Quic.InitialInstall.ARM64
open Quic.Baseline Quic.InitialInstall.Registered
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
    dsimp only
    rw [← actual.1,← actual.2]
    simp only [registered,childPC,copyPC,BitVec.sub_eq_add_neg]
    constructor <;> ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change Arm64.State at s
      change Entry (platform os) base s ∧ Grants (platform os) base s ∧ CopyCode base s at e
      exact e.1.length
    · intro n hn
      change 11 + 411788 + 16 + 294 + 15 + 294 + 13 ≤ 786000
      decide
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact fun base => equal (platform os) base

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.InitialInstall.ARM64
