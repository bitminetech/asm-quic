import Expected.QuicHandshakeKeysRISCV64Registered
import Proofs.QuicHandshakeKeysRegistered
import Proofs.QuicHandshakeKeysRISCV64Equal

noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open Quic.Baseline Quic.HandshakeKeys.Registered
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
    obtain ⟨h,e,a,w,z⟩ := actual
    unfold Targets
    rw [← h,← e,← a,← w,← z]
    simp only [registered,secretPC,installPC,expandPC,extractPC,BitVec.sub_eq_add_neg]
    all_goals repeat' first | apply And.intro | ac_rfl
  · refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
    · intro base s e
      change Invocation at s
      change Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights at e
      exact e.1.size
    · intro n hn
      change 64 + 2 * 22151 + 2 * (43 + (32 + Native.budget n) + 91280) + (48 + 2 * (59 + 3 * 91280)) + 91280 ≤ 2400000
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

end Quic.HandshakeKeys.RISCV64
