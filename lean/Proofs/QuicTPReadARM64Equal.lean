import Proofs.QuicTPReadLinked
import Proofs.QuicTPReadARM64Admitted
import Proofs.QuicVgetARM64Baseline
import Proofs.QuicCidIsARM64Baseline

namespace Quic.TPRead.ARM64
open Arm64
open Quic.Baseline (Equal)
open Quic.TPRead.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.Vget.ARM64.linux_equal,Quic.CidIs.ARM64.linux_equal⟩
  | windows => exact ⟨Quic.Vget.ARM64.windows_equal,Quic.CidIs.ARM64.windows_equal⟩
  | macos => exact ⟨Quic.Vget.ARM64.macos_equal,Quic.CidIs.ARM64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l a e
    change Admitted l a at e
    obtain ⟨_,_,t,h,_,_⟩ := singleRun e.loaded e.decode e.compare
    exact ⟨t,h.first,h.unique⟩
  · intro l a t e run
    change Admitted l a at e
    obtain ⟨log,n,u,h,bound,_⟩ := singleRun e.loaded e.decode e.compare
    have eq := h.unique t run
    subst t
    refine ⟨e.loaded.geometry,e.loaded.valid,⟨log,h.route,?_⟩,h.restored,
      ⟨n,congrArg some h.returned,h.exactBytes,h.rollback⟩,h.kept⟩
    rw [cost_eq];exact bound
  · intro l a t k d u e run f run' visible
    change Admitted l a at e
    change Admitted k d at f
    obtain ⟨layout,ctx,pub,tx⟩ := visible
    obtain ⟨log,n,x,y,left,right,_⟩ :=
      pairedRuns e.loaded f.loaded e.decode f.decode e.compare f.compare layout ctx pub
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    exact ⟨log,log,left.route,right.route,congrArg some (left.returned.trans right.returned.symm),rfl⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.TPRead.ARM64
