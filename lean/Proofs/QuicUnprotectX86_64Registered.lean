import Expected.QuicUnprotectX86_64Registered
import Proofs.QuicUnprotectRegistered
import Proofs.QuicUnprotectX86Bound

noncomputable section
namespace Quic.Unprotect.X86_64
open Quic.Baseline Quic.Unprotect.Registered
open Quic.TlsHash.X86_64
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
    rw [← actual.1,← actual.2.1,← actual.2.2]
    simp only [registered,childPC,copyPC,maskPC,BitVec.sub_eq_add_neg]
    exact ⟨by ac_rfl,by ac_rfl,by ac_rfl⟩
  · unfold Limits
    cases os <;> decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    obtain ⟨log,x,y⟩ := equal (systemOS os) base a.1 b.1 a.2 b.2 ea eb vis
    exact ⟨log,⟨x,boundRun x⟩,⟨y,boundRun y⟩⟩

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.Unprotect.X86_64
