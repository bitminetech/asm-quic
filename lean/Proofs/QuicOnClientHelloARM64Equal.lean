import Expected.QuicOnClientHelloARM64Machine
import Proofs.QuicOnClientHelloLinked
import Proofs.QuicOnClientHelloClaim
import Proofs.QuicOnClientHelloARM64Complete
import Proofs.QuicRd16ARM64Baseline
import Proofs.QuicRd8ARM64Baseline
import Proofs.QuicAlpnLibp2pARM64Baseline
import Proofs.QuicSigalgsOkARM64Baseline
import Proofs.QuicTPReadARM64Equal

namespace Quic.OnClientHello.ARM64
open Arm64
open Quic.Baseline (Equal)
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.Rd16.ARM64.linux_equal,Quic.Rd8.ARM64.linux_equal,
      Quic.AlpnLibp2p.ARM64.linux_equal, Quic.SigalgsOk.ARM64.linux_equal,
      Quic.TPRead.ARM64.linux_equal⟩
  | windows => exact ⟨Quic.Rd16.ARM64.windows_equal,Quic.Rd8.ARM64.windows_equal,
      Quic.AlpnLibp2p.ARM64.windows_equal, Quic.SigalgsOk.ARM64.windows_equal,
      Quic.TPRead.ARM64.windows_equal⟩
  | macos => exact ⟨Quic.Rd16.ARM64.macos_equal,Quic.Rd8.ARM64.macos_equal,
      Quic.AlpnLibp2p.ARM64.macos_equal, Quic.SigalgsOk.ARM64.macos_equal,
      Quic.TPRead.ARM64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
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
      ⟨n,congrArg some h.returned,h.delivered⟩⟩
  · intro l g t k j u e run f run' visible
    obtain ⟨a,r⟩ := g
    obtain ⟨d,q⟩ := j
    change Admitted l a r at e
    change Admitted k d q at f
    obtain ⟨same,layout,sent,ctx,pub,tx⟩ := visible
    change r = q at same
    subst q
    obtain ⟨log,n,x,y,left,right,_⟩ := pairedRuns e f layout sent ctx pub tx
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    exact ⟨log,log,left.route,right.route,congrArg some (left.returned.trans right.returned.symm),rfl⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.OnClientHello.ARM64
