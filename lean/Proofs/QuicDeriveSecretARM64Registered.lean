import Expected.QuicDeriveSecretARM64Registered
import Proofs.QuicDeriveSecretRegistered
import Proofs.QuicDeriveSecretARM64Equal

noncomputable section
namespace Quic.DeriveSecret.ARM64
open Quic.Baseline Quic.DeriveSecret.Registered
open Quic.TlsHash.ARM64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold PlacementOK
    cases os <;> decide +kernel
  · intro slide
    have actual : Targets (registered os) (linkMap (registered os).profile) 0 := by
      unfold Targets
      cases os <;> decide +kernel
    simp only [Targets,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at actual
    obtain ⟨h,e,a⟩ := actual
    unfold Targets
    rw [← h,← e,← a]
    simp only [registered,hashPC,expandPC,Native.target]
    all_goals repeat' first | apply And.intro | ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change Arm64.State at s
      change Entry base (relocation os) s ∧ Grants (platform os) base s at e
      exact e.1.hash.layout.count
    · intro n hn
      change 28 + (17 + Native.budget n) + 48667 ≤ 710000
      unfold Native.budget
      omega
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact fun base => equal (platform os) base (relocation os)

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.DeriveSecret.ARM64
