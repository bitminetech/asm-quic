import Expected.QuicSendVNX86_64Registered
import Proofs.QuicSendVNRegistered
import Proofs.QuicSendVNX86Equal

noncomputable section
namespace Quic.SendVN.X86_64
open Quic.Baseline Quic.SendVN.Registered
open Quic.TlsHash.X86_64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply implement
  · unfold PlacementOK
    cases os <;> decide +kernel
  · intro slide
    have h : (shaPC os) (linkMap os.profile).entry = child os.profile := by
      cases os <;> decide +kernel
    change (shaPC os) ((linkMap os.profile).entry + slide) = child os.profile + slide
    rw [← h]
    unfold shaPC Quic.Random.X86_64.shaPC randomPC
    simp only [BitVec.sub_eq_add_neg]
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
    have h : randomPC (linkMap os.profile).entry = (linkMap os.profile).randomEntry := by
      cases os <;> decide +kernel
    change randomPC ((linkMap os.profile).entry + slide) = (linkMap os.profile).randomEntry + slide
    rw [← h]
    unfold randomPC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · intro slide
    have h : actionPC (linkMap os.profile).entry = (linkMap os.profile).actionEntry := by
      cases os <;> decide +kernel
    change actionPC ((linkMap os.profile).entry + slide) = (linkMap os.profile).actionEntry + slide
    rw [← h]
    unfold actionPC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · unfold Limits
    cases os <;> decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    obtain ⟨first,mid,last,l,r⟩ := equal os base a b ea eb vis
    exact ⟨(first,mid,last),l,r⟩

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.SendVN.X86_64
