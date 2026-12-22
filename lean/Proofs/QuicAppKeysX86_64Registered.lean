import Expected.QuicAppKeysX86_64Registered
import Proofs.QuicAppKeysRegistered
import Proofs.QuicAppKeysX86Equal

noncomputable section
namespace Quic.AppKeys.X86_64
open Quic.Baseline Quic.AppKeys.Registered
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
    obtain ⟨h,e,a,w⟩ := actual
    unfold Targets
    rw [← h,← e,← a,← w]
    simp only [registered,secretPC,installPC,nextPC,BitVec.sub_eq_add_neg]
    all_goals repeat' first | apply And.intro | ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change X86.Cpu at s
      change Entry base s ∧ Grants (platform os) (relocation os) base s at e
      exact e.1.size
    · intro n hn
      change 30 + 2 * (29 + (18 + Native.steps n) + 95246) + (30 + 2 * (42 + 3 * 95246)) + (33 + 95246 + (42 + 3 * 95246)) ≤ 2400000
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

end Quic.AppKeys.X86_64
