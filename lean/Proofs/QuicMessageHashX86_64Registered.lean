import Expected.QuicMessageHashX86_64Registered
import Proofs.QuicMessageHashRegistered
import Proofs.QuicMessageHashX86Equal

noncomputable section
namespace Quic.MessageHash.X86_64
open Quic.Baseline Quic.MessageHash.Registered
open Quic.TlsHash.X86_64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold Geometry Quic.TlsHash.Registered.Geometry
    cases os <;> decide +kernel
  · intro slide
    have h : hashPC (linkMap os.profile).entry = (Quic.TlsHash.Registered.linked os.profile).entry := by
      cases os <;> decide +kernel
    change hashPC ((linkMap os.profile).entry + slide) = (Quic.TlsHash.Registered.linked os.profile).entry + slide
    rw [← h]
    unfold hashPC
    ac_rfl
  · intro base s e
    change X86.Cpu at s
    change Entry (relocation os) base s at e
    exact e.layout.2.2.2.2.1
  · intro n hn
    change 64 + (18 + Native.steps n) ≤ 610000
    unfold Native.steps
    split <;> omega
  · intro s
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    exact equal (relocation os) base a b ea eb vis

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.MessageHash.X86_64
