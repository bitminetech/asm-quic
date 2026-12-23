import Expected.QuicInitialKeysRISCV64Registered
import Proofs.QuicInitialKeysRegistered
import Proofs.QuicInitialKeysRISCV64Equal

noncomputable section
namespace Quic.InitialKeys.RISCV64
open Quic.Baseline Quic.InitialKeys.Registered
open Quic.TlsHash.RISCV64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline : Equal (requirements (registered)) := by
  apply implement
  · unfold PlacementOK
    decide +kernel
  · intro slide
    have actual : Targets registered 0 := by
      unfold Targets
      decide +kernel
    simp [Targets] at actual
    unfold Targets
    rw [← actual]
    simp only [registered,childPC]
    ac_rfl
  · refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
    · intro base s e
      change Invocation at s
      change Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights at e
      change (count s.mapping s.machine) < 2^64
      unfold count
      exact BitVec.isLt _
    · intro n
      change (if n ≤ 20 then 39 + 752783 else 35) ≤ 786000
      split <;> decide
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

end Quic.InitialKeys.RISCV64
