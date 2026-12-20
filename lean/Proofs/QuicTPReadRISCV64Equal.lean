import Proofs.QuicTPReadLinked
import Proofs.QuicTPReadRISCV64Admitted
import Proofs.QuicVgetRISCV64Baseline
import Proofs.QuicCidIsRISCV64Baseline
import Proofs.QuicCopyRISCV64Baseline

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.TPRead.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem childProof : contracts := by
  exact ⟨Quic.Vget.RISCV64.linux_equal,Quic.CidIs.RISCV64.linux_equal,Quic.Copy.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ childProof
  · intro l a e
    change Admitted l a at e
    obtain ⟨_,_,t,h,_,_⟩ := singleRun e.loaded e.decode e.compare e.copy
    exact ⟨t,h.first,h.unique⟩
  · intro l a t e run
    change Admitted l a at e
    obtain ⟨log,n,u,h,bound,_⟩ := singleRun e.loaded e.decode e.compare e.copy
    have eq := h.unique t run
    subst t
    refine ⟨e.loaded.geometry,e.loaded.valid,⟨log,h.route,?_⟩,h.restored,
      ⟨n,h.returned,h.exactBytes,h.rollback⟩,h.kept⟩
    rw [cost_eq];exact bound
  · intro l a t k d u e run f run' visible
    change Admitted l a at e
    change Admitted k d at f
    obtain ⟨layout,ctx,pub,tx⟩ := visible
    obtain ⟨log,n,x,y,left,right,_⟩ :=
      pairedRuns e.loaded f.loaded e.decode f.decode e.compare f.compare e.copy f.copy layout ctx pub tx
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    exact ⟨log,log,left.route,right.route,left.returned.trans right.returned.symm,rfl⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.TPRead.RISCV64
