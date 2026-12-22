import Expected.QuicFinMessageARM64Registered
import Proofs.QuicFinMessageRegistered
import Proofs.QuicFinMessageARM64Equal

noncomputable section
namespace Quic.FinMessage.ARM64
open Quic.Baseline Quic.FinMessage.Registered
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
    unfold Targets
    rw [← actual]
    simp only [registered,macPC,BitVec.sub_eq_add_neg]
    ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change Arm64.State at s
      change Entry (platform os) base s ∧ Supply (platform os) base (relocation os) s at e
      exact e.1.length
    · intro n hn
      change 25 + 35 + 48667 + 2 + (17 + Native.budget n) + 11 + 30 + 9 + 21741 + 8 ≤ 730040
      unfold Native.budget
      omega
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact fun base => equal (platform os) base (relocation os)

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.FinMessage.ARM64
