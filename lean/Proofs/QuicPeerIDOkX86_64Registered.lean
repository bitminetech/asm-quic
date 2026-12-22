import Expected.QuicPeerIDOkX86_64Registered
import Proofs.QuicPeerIDOkRegistered
import Proofs.QuicPeerIDOkX86Equal

noncomputable section
namespace Quic.PeerIDOk.X86_64
open Quic.Baseline Quic.PeerIDOk.Registered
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
  · intro slide
    have h : copyPC (linkMap os.profile).entry = (linkMap os.profile).copyEntry := by
      cases os <;> decide +kernel
    change copyPC ((linkMap os.profile).entry + slide) = (linkMap os.profile).copyEntry + slide
    rw [← h]
    unfold copyPC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · intro slide
    have h : comparePC (linkMap os.profile).entry = (linkMap os.profile).compareEntry := by
      cases os <;> decide +kernel
    change comparePC ((linkMap os.profile).entry + slide) = (linkMap os.profile).compareEntry + slide
    rw [← h]
    unfold comparePC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · intro slide
    have h : equalPC (linkMap os.profile).entry = tailEntry os.profile := by
      cases os <;> decide +kernel
    change equalPC ((linkMap os.profile).entry + slide) = tailEntry os.profile + slide
    rw [← h]
    unfold equalPC comparePC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · refine ⟨by cases os <;> decide +kernel,?_⟩
    intro n hn
    change Native.steps n ≤ 16000
    unfold Native.steps
    split <;> omega
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    exact equal (win os) base a b ea eb vis

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.PeerIDOk.X86_64
