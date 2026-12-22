import Expected.QuicHkdfExtractARM64Registered
import Proofs.QuicHkdfExtractRegistered
import Proofs.QuicHkdfExtractARM64Equal

noncomputable section
namespace Quic.HkdfExtract.ARM64
open Quic.Baseline Quic.HkdfExtract.Registered
open Quic.TlsHash.ARM64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply implement
  · unfold PlacementOK
    cases os <;> decide +kernel
  · intro slide
    have actual : Targets (registered os) (linkMap (registered os).profile) 0 := by
      unfold Targets
      cases os <;> decide +kernel
    simp only [Targets,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at actual
    obtain ⟨c,z,h,e,a⟩ := actual
    unfold Targets
    rw [← c,← z,← h,← e,← a]
    cases os <;> simp only [registered,copyPC,zeroPC,win,hmacPC,BitVec.sub_eq_add_neg,if_true,if_false,Bool.false_eq_true]
    all_goals repeat' first | apply And.intro | ac_rfl
  · unfold Limits
    cases os <;> decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl⟩
  · exact fun base => equal os base

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.HkdfExtract.ARM64
