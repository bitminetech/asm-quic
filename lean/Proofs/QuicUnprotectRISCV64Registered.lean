import Expected.QuicUnprotectRISCV64Registered
import Proofs.QuicUnprotectRegistered
import Proofs.QuicUnprotectRISCV64Bound

noncomputable section
namespace Quic.Unprotect.RISCV64
open Quic.Baseline Quic.Unprotect.Registered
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
    dsimp only
    rw [← actual.1,← actual.2.1,← actual.2.2]
    simp only [registered,childPC,copyPC,maskPC,BitVec.sub_eq_add_neg]
    exact ⟨by ac_rfl,by ac_rfl,by ac_rfl⟩
  · unfold Limits
    decide +kernel
  · intro s
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public a b at vis
    obtain ⟨rfl,h⟩ := vis
    obtain ⟨log,x,y⟩ := equal p base a b ra rb ea eb h
    exact ⟨log,⟨x,boundRun x⟩,⟨y,boundRun y⟩⟩

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.Unprotect.RISCV64
