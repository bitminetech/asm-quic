import Expected.QuicDeriveSecretX86_64Registered
import Proofs.QuicDeriveSecretRegistered
import Proofs.QuicDeriveSecretX86Equal

noncomputable section
namespace Quic.DeriveSecret.X86_64
open Quic.Baseline Quic.DeriveSecret.Registered
open Quic.TlsHash.X86_64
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
    simp [Targets] at actual
    obtain ⟨h,e,a⟩ := actual
    unfold Targets
    rw [← h,← e,← a]
    simp only [registered,hashPC,expandPC,shaPC,target]
    all_goals repeat' first | apply And.intro | ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change X86.Cpu at s
      change Entry (relocation os) base s ∧ Grants (platform os) base s at e
      exact e.1.layout.2.2.2.2.1
    · intro n hn
      change 29 + (18 + Native.steps n) + 95246 ≤ 710000
      unfold Native.steps
      split <;> omega
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact equal (platform os) (relocation os)

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.DeriveSecret.X86_64
