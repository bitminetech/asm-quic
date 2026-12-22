import Expected.QuicFinMessageX86_64Registered
import Proofs.QuicFinMessageRegistered
import Proofs.QuicFinMessageX86Equal

noncomputable section
namespace Quic.FinMessage.X86_64
open Quic.Baseline Quic.FinMessage.Registered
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
    unfold Targets
    rw [← actual]
    simp only [registered,macPC,BitVec.sub_eq_add_neg]
    ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change X86.Cpu at s
      change Entry (platform os) base s ∧ Supply (platform os) (relocation os) base s at e
      exact e.1.length
    · intro n hn
      change 24 + 24 + 95246 + 2 + (18 + Native.steps n) + 12 + 36 + 9 + 21023 + 8 ≤ 730040
      unfold Native.steps
      split <;> omega
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact equal (platform os) (relocation os)

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.FinMessage.X86_64
