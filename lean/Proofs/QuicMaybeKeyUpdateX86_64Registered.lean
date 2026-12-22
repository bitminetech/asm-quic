import Expected.QuicMaybeKeyUpdateX86_64Registered
import Proofs.QuicMaybeKeyUpdateRegistered
import Proofs.QuicMaybeKeyUpdateX86Equal

noncomputable section
namespace Quic.MaybeKeyUpdate.X86_64
open Quic.Baseline Quic.MaybeKeyUpdate.Registered
open Quic.ExpandLabel.X86_64 (OS)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply implement
  · unfold PlacementOK Quic.KeyUpdate.Registered.PlacementOK
    cases os <;> decide +kernel
  · intro slide
    have actual : Targets (registered os) (linkMap (registered os).profile) 0 := by
      unfold Targets
      cases os <;> decide +kernel
    simp only [Targets,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at actual
    obtain ⟨h,u⟩ := actual
    unfold Targets
    rw [← h,← u]
    simp only [registered,updatePC,timerPC,BitVec.sub_eq_add_neg]
    all_goals repeat' first | apply And.intro | ac_rfl
  · unfold Limits
    cases os <;> decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact equal os

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.MaybeKeyUpdate.X86_64
