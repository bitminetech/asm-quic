import Expected.QuicMaybeKeyUpdateRISCV64Registered
import Proofs.QuicMaybeKeyUpdateRegistered
import Proofs.QuicMaybeKeyUpdateRISCV64Equal

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open Quic.Baseline Quic.MaybeKeyUpdate.Registered
open Quic.TlsHash.RISCV64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline : Equal (requirements (registered)) := by
  apply implement
  · unfold PlacementOK Quic.KeyUpdate.Registered.PlacementOK
    decide +kernel
  · intro slide
    have actual : Targets registered (linkMap registered.profile) 0 := by
      unfold Targets
      decide +kernel
    simp only [Targets,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at actual
    obtain ⟨h,u⟩ := actual
    unfold Targets
    rw [← h,← u]
    simp only [registered,updatePC,timerPC,BitVec.sub_eq_add_neg]
    all_goals repeat' first | apply And.intro | ac_rfl
  · unfold Limits
    decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public p a b at vis
    obtain ⟨rfl,h⟩ := vis
    exact equal base p a b ra rb ea eb h

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.MaybeKeyUpdate.RISCV64
