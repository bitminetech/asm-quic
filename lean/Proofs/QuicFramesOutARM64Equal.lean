import Expected.QuicFramesOutARM64Machine
import Proofs.QuicFramesOutLinked
import Proofs.QuicFramesOutClaim
import Proofs.QuicFramesOutARM64Paired
import Proofs.QuicAppPendingARM64Equal
import Proofs.QuicAckFrameARM64Equal
import Proofs.QuicSpaceARM64
import Proofs.QuicMayElicitARM64Baseline
import Proofs.QuicVputARM64Baseline
import Proofs.QuicVput2ARM64Baseline
import Proofs.QuicCopyARM64Baseline
import Proofs.QuicAddRefARM64Equal
import Proofs.QuicElicitARM64Baseline
import Proofs.QuicAppFramesARM64Equal

noncomputable section
namespace Quic.FramesOut.ARM64
open Quic.Baseline (Equal)
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.AppPending.ARM64.linux_equal, Quic.AckFrame.ARM64.linux_equal,
      Quic.Space.ARM64.linux_equal, Quic.MayElicit.ARM64Frame.linux_equal,
      Quic.Vput.ARM64.linux_equal, Quic.Vput2.ARM64.linux_equal,
      Quic.Copy.ARM64.linux_equal, Quic.AddRef.ARM64.linux_equal,
      Quic.Elicit.ARM64.linux_equal, Quic.AppFrames.ARM64.linux_equal⟩
  | windows => exact ⟨Quic.AppPending.ARM64.windows_equal, Quic.AckFrame.ARM64.windows_equal,
      Quic.Space.ARM64.windows_equal, Quic.MayElicit.ARM64Frame.windows_equal,
      Quic.Vput.ARM64.windows_equal, Quic.Vput2.ARM64.windows_equal,
      Quic.Copy.ARM64.windows_equal, Quic.AddRef.ARM64.windows_equal,
      Quic.Elicit.ARM64.windows_equal, Quic.AppFrames.ARM64.windows_equal⟩
  | macos => exact ⟨Quic.AppPending.ARM64.macos_equal, Quic.AckFrame.ARM64.macos_equal,
      Quic.Space.ARM64.macos_equal, Quic.MayElicit.ARM64Frame.macos_equal,
      Quic.Vput.ARM64.macos_equal, Quic.Vput2.ARM64.macos_equal,
      Quic.Copy.ARM64.macos_equal, Quic.AddRef.ARM64.macos_equal,
      Quic.Elicit.ARM64.macos_equal, Quic.AppFrames.ARM64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,t,h⟩ := singleRun e g.images
    exact ⟨t,h.done.first,h.done.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,u,h⟩ := singleRun e g.images
    have eq := h.done.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.done.route,h.bound⟩,h.done.abi,congrArg some h.done.value,h.done.delivered,h.done.keep⟩
  · intro l g t k d u e run f run' vis
    change Guest os at g d
    obtain ⟨a,r,w,i⟩ := g
    obtain ⟨b,q,z,j⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨same,layout,buffers,links,pub,schedule,packet,headers⟩ := vis
    change r = q at same
    change w = z at layout
    subst q z
    obtain ⟨xs,x,left⟩ := singleRun e i
    obtain ⟨ys,y,right⟩ := singleRun f j
    have equal := pairedRuns e f buffers links pub schedule packet headers left right
    have eq := left.done.unique t run
    have eq' := right.done.unique u run'
    subst t u
    exact ⟨_,_,left.done.route,right.done.route,congrArg some (left.done.value.trans right.done.value.symm),equal⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.FramesOut.ARM64
