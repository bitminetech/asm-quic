import Expected.QuicHandshakeKeysARM64Registered
import Proofs.QuicHandshakeKeysRegistered
import Proofs.QuicHandshakeKeysARM64Equal

noncomputable section
namespace Quic.HandshakeKeys.ARM64
open Quic.Baseline Quic.HandshakeKeys.Registered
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
    obtain ⟨h,e,a,w,z⟩ := actual
    unfold Targets
    rw [← h,← e,← a,← w,← z]
    simp only [registered,secretPC,installPC,expandPC,extractPC,BitVec.sub_eq_add_neg]
    all_goals repeat' first | apply And.intro | ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change Arm64.State at s
      change Entry base s ∧ Grants (platform os) base (relocation os) s at e
      exact e.1.size
    · intro n hn
      change 44 + 2 * 21939 + 2 * (28 + (17 + Native.budget n) + 48667) + (30 + 2 * (41 + 3 * 48667)) + 48667 ≤ 2400000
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

end Quic.HandshakeKeys.ARM64
