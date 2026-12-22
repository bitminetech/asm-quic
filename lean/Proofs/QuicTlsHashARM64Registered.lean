import Expected.QuicTlsHashARM64Registered
import Proofs.QuicTlsHashRegistered
import Proofs.QuicTlsHashARM64Native

noncomputable section
namespace Quic.TlsHash.ARM64
open Quic.Baseline Quic.TlsHash.Registered
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold Geometry
    cases os <;> decide +kernel
  · intro slide
    have h : (fun b => Native.target b (relocation os)) (linked os.profile).entry = (linked os.profile).child := by
      cases os <;> decide +kernel
    change (fun b => Native.target b (relocation os)) ((linked os.profile).entry + slide) = (linked os.profile).child + slide
    rw [← h]
    dsimp only
    unfold Native.target
    ac_rfl
  · intro base s e
    change Arm64.State at s
    change Native.Entry base (relocation os) s at e
    exact e.layout.count
  · intro n hn
    change 17 + Native.budget n ≤ 610000
    unfold Native.budget
    omega
  · intro s
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · intro base a b ea eb vis
    obtain ⟨pre,body,post,l,r⟩ := Native.equal base (relocation os) a b ea eb vis
    exact ⟨(pre,body,post),l,r⟩

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.TlsHash.ARM64
