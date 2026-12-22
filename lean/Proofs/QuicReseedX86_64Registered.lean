import Expected.QuicReseedX86_64Registered
import Proofs.QuicReseedRegistered
import Proofs.QuicReseedX86Equal

noncomputable section
namespace Quic.Reseed.X86_64
open Quic.Baseline Quic.Reseed.Registered
open Quic.TlsHash.X86_64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold Geometry
    cases os <;> decide +kernel
  · intro slide
    have h : (shaPC (win os)) (linkMap os.profile).entry = child os.profile := by
      cases os <;> decide +kernel
    change (shaPC (win os)) ((linkMap os.profile).entry + slide) = child os.profile + slide
    rw [← h]
    unfold shaPC
    ac_rfl
  · unfold Limits
    cases os <;> decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    obtain ⟨pre,body,post,l,r⟩ := equal (win os) base a b ea eb vis
    exact ⟨(pre,body,post),l,r⟩

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.Reseed.X86_64
