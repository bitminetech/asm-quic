import Expected.QuicInitialDeriveRISCV64Registered
import Proofs.QuicInitialDeriveRegistered
import Proofs.QuicInitialDeriveRISCV64Equal

noncomputable section
namespace Quic.InitialDerive.RISCV64
open Quic.Baseline Quic.InitialDerive.Registered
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
    rw [← actual.1,← actual.2.1,← actual.2.2.1,← actual.2.2.2.1,← actual.2.2.2.2]
    simp only [registered,copyPC,hmacPC,expandPC,derivePC,BitVec.sub_eq_add_neg]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ac_rfl
  · refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
    · intro base s e
      change Invocation at s
      change Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights at e
      exact e.1.length
    · intro n hn
      change 386 + 22000 + 2 * (9 + 91280 + 3 + (59 + 3 * 91280)) + 15 ≤ 786000
      decide
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public p a b at vis
    obtain ⟨rfl,h⟩ := vis
    exact equal p base a b ra rb ea eb h

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.InitialDerive.RISCV64
