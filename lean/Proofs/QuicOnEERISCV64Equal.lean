import Expected.QuicOnEERISCV64Machine
import Proofs.QuicOnEELinked
import Proofs.QuicOnEEClaim
import Proofs.QuicOnEERISCV64Complete
import Proofs.QuicRd16RVBaseline
import Proofs.QuicAlpnLibp2pRISCV64Baseline
import Proofs.QuicTPReadRISCV64Equal

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.OnEE.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem childProof : contracts := by
  exact ⟨Quic.Rd16.RISCV64.linux_equal,Quic.AlpnLibp2p.RISCV64.linux_equal,
      Quic.TPRead.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ childProof
  · intro l g e
    change Admitted l g.1 g.2 at e
    obtain ⟨_,_,t,h,_⟩ := singleRun e
    exact ⟨t,h.first,h.unique⟩
  · intro l g t e run
    change Admitted l g.1 g.2 at e
    obtain ⟨log,n,u,h,bound⟩ := singleRun e
    have eq := h.unique t run
    subst t
    exact ⟨e.loaded.geometry,e.loaded.valid,⟨log,h.route,bound⟩,h.restored,
      ⟨n,h.returned,h.delivered⟩⟩
  · intro l g t k j u e run f run' visible
    obtain ⟨a,r⟩ := g
    obtain ⟨d,q⟩ := j
    change Admitted l a r at e
    change Admitted k d q at f
    obtain ⟨same,layout,ctx,pub,tx⟩ := visible
    change r = q at same
    subst q
    obtain ⟨log,n,x,y,left,right,_⟩ := pairedRuns e f layout ctx pub tx
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    have leftStatus : x.regs.get? .x10 = some (BitVec.ofNat 64 n) := left.returned
    have rightStatus : y.regs.get? .x10 = some (BitVec.ofNat 64 n) := right.returned
    exact ⟨log,log,left.route,right.route,leftStatus.trans rightStatus.symm,rfl⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.OnEE.RISCV64
