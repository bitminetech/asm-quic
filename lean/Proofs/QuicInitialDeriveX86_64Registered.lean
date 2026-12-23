import Expected.QuicInitialDeriveX86_64Registered
import Proofs.QuicInitialDeriveRegistered
import Proofs.QuicInitialDeriveX86Equal

noncomputable section
namespace Quic.InitialDerive.X86_64
open Quic.Baseline Quic.InitialDerive.Registered
open Quic.TlsHash.X86_64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline (os : System) : Equal (requirements (registered os)) := by
  apply implement
  · unfold PlacementOK
    cases os <;> decide +kernel
  · intro slide
    have actual : Targets (registered os) (linkMap (registered os).profile) 0 := by
      unfold Targets
      cases os <;> decide +kernel
    simp [Targets] at actual
    unfold Targets
    rw [← actual.1,← actual.2.1,← actual.2.2.1,← actual.2.2.2.1,← actual.2.2.2.2]
    simp only [registered,copyPC,extractPC,hmacPC,expandPC,derivePC,BitVec.sub_eq_add_neg]
    split <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> ac_rfl
  · refine ⟨by cases os <;> decide +kernel,by cases os <;> decide +kernel,?_,?_⟩
    · intro base s e
      change X86.Cpu at s
      change Entry (platform os) base s ∧ Grants (platform os) base s at e
      exact e.1.length
    · intro n hn
      change 110 + 22000 + 2 * (8 + 95246 + 3 + (42 + 3 * 95246)) + 8 ≤ 786000
      decide
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact equal (platform os)

theorem linux_equal : LinuxExpected := baseline .linux
#print axioms linux_equal
theorem windows_equal : WindowsExpected := baseline .windows
#print axioms windows_equal
theorem macos_equal : MacosExpected := baseline .macos
#print axioms macos_equal

end Quic.InitialDerive.X86_64
