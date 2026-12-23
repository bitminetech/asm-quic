import Expected.QuicInitialInstallRISCV64Registered
import Proofs.QuicInitialInstallRegistered
import Proofs.QuicInitialInstallRISCV64Equal

noncomputable section
namespace Quic.InitialInstall.RISCV64
open Quic.Baseline Quic.InitialInstall.Registered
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
    rw [← actual.1,← actual.2]
    simp only [registered,childPC,copyPC,BitVec.sub_eq_add_neg]
    constructor <;> ac_rfl
  · refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
    · intro base s e
      change Invocation at s
      change Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights ∧ CopyResources s.mapping base s.machine at e
      exact e.1.length
    · intro n hn
      change 17 + 752783 + 17 + 345 + 16 + 345 + 20 ≤ 786000
      decide
  · intro s
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public p a b at vis
    obtain ⟨rfl,h⟩ := vis
    exact equal p base a b ra rb ea eb h

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.InitialInstall.RISCV64
