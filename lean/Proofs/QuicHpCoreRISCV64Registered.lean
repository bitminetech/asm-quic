import Expected.QuicHpCoreRISCV64Registered
import Proofs.QuicHpCoreRegistered
import Proofs.QuicHpCoreRISCV64Equal

noncomputable section
namespace Quic.HpCore.RISCV64
open Quic.Baseline Quic.HpCore.Registered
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
    simp only [registered,childPC,BitVec.sub_eq_add_neg]
    ac_rfl
  · unfold Limits
    decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public a b at vis
    obtain ⟨rfl,h⟩ := vis
    exact equal p base a b ra rb ea eb h

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.HpCore.RISCV64
