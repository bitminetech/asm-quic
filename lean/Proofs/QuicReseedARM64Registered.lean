import Expected.QuicReseedARM64Registered
import Proofs.QuicReseedRegistered
import Proofs.QuicReseedARM64Equal

noncomputable section
namespace Quic.Reseed.ARM64
open Quic.Baseline Quic.Reseed.Registered
open Quic.TlsHash.ARM64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold Geometry
    cases os <;> decide +kernel
  · intro slide
    have h : (fun base => shaPC base (delta os)) (linkMap os.profile).entry = child os.profile := by
      cases os <;> decide +kernel
    change (fun base => shaPC base (delta os)) ((linkMap os.profile).entry + slide) = child os.profile + slide
    rw [← h]
    dsimp only
    unfold shaPC
    ac_rfl
  · unfold Limits
    cases os <;> decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    exact equal base (delta os) a b ea eb vis

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.Reseed.ARM64
