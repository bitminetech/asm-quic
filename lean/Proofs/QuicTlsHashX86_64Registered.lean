import Expected.QuicTlsHashX86_64Registered
import Proofs.QuicTlsHashRegistered
import Proofs.QuicTlsHashX86_64Native

noncomputable section
namespace Quic.TlsHash.X86_64
open Quic.Baseline Quic.TlsHash.Registered
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold Geometry
    cases os <;> decide +kernel
  · intro slide
    have h : (target (relocation os)) (linked os.profile).entry = (linked os.profile).child := by
      cases os <;> decide +kernel
    change (target (relocation os)) ((linked os.profile).entry + slide) = (linked os.profile).child + slide
    rw [← h]
    unfold target
    ac_rfl
  · intro base s e
    change X86.Cpu at s
    change Native.Entry (relocation os) base s at e
    exact e.layout.2.2.2.2.1
  · intro n hn
    change 18 + Native.steps n ≤ 610000
    unfold Native.steps
    split <;> omega
  · intro s
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · intro base a b ea eb vis
    obtain ⟨pre,body,post,x,y,l,r⟩ := Native.equal (relocation os) base a b ea eb vis
    exact ⟨(pre,body,post),⟨x,l⟩,⟨y,r⟩⟩

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.TlsHash.X86_64
