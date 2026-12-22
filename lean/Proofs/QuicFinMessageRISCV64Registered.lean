import Expected.QuicFinMessageRISCV64Registered
import Proofs.QuicFinMessageRegistered
import Proofs.QuicFinMessageRISCV64Equal

noncomputable section
namespace Quic.FinMessage.RISCV64
open Quic.Baseline Quic.FinMessage.Registered
open Quic.TlsHash.RISCV64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline : Equal (requirements (registered)) := by
  apply implement
  · unfold PlacementOK
    decide +kernel
  · intro slide
    have actual : Targets registered (linkMap registered.profile) 0 := by
      unfold Targets
      decide +kernel
    simp only [Targets,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at actual
    unfold Targets
    rw [← actual]
    simp only [registered,macPC,BitVec.sub_eq_add_neg]
    ac_rfl
  · refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
    · intro base s e
      change Invocation at s
      change Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights at e
      exact e.1.length
    · intro n hn
      change 40 + 36 + 91280 + 2 + (32 + Native.budget n) + 11 + 37 + 9 + 21545 + 15 ≤ 730040
      unfold Native.budget
      split <;> omega
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public p a b at vis
    obtain ⟨rfl,h⟩ := vis
    exact equal base p a b ra rb ea eb h

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.FinMessage.RISCV64
