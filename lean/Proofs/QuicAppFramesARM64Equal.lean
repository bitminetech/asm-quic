import Expected.QuicAppFramesARM64Machine
import Proofs.QuicAppFramesLinked
import Proofs.QuicAppFramesClaim
import Proofs.QuicAppFramesARM64Paired
import Proofs.QuicMayElicitARM64Baseline
import Proofs.QuicVputARM64Baseline
import Proofs.QuicStreamAtARM64
import Proofs.QuicAddRefARM64Equal
import Proofs.QuicStreamOutARM64Equal
import Proofs.QuicElicitARM64Baseline

noncomputable section
namespace Quic.AppFrames.ARM64
open Quic.Baseline (Equal)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.MayElicit.ARM64Frame.linux_equal,Quic.Vput.ARM64.linux_equal,
      Quic.StreamAt.ARM64.linux_equal,Quic.AddRef.ARM64.linux_equal,
      Quic.Elicit.ARM64.linux_equal,
      Quic.StreamOut.ARM64.linux_equal⟩
  | windows => exact ⟨Quic.MayElicit.ARM64Frame.windows_equal,Quic.Vput.ARM64.windows_equal,
      Quic.StreamAt.ARM64.windows_equal,Quic.AddRef.ARM64.windows_equal,
      Quic.Elicit.ARM64.windows_equal,
      Quic.StreamOut.ARM64.windows_equal⟩
  | macos => exact ⟨Quic.MayElicit.ARM64Frame.macos_equal,Quic.Vput.ARM64.macos_equal,
      Quic.StreamAt.ARM64.macos_equal,Quic.AddRef.ARM64.macos_equal,
      Quic.Elicit.ARM64.macos_equal,
      Quic.StreamOut.ARM64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,t,h⟩ := singleRun e g.images
    exact ⟨t,h.first,h.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,u,h⟩ := singleRun e g.images
    have eq := h.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.route,h.bound⟩,h.abi,congrArg some h.value,h.delivered,h.keep⟩
  · intro l g t k d u e run f run' vis
    change Guest os at g d
    obtain ⟨a,r,w,i⟩ := g
    obtain ⟨b,q,z,j⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨same,layout,buffers,links,pub,packet,headers⟩ := vis
    change r = q at same
    change w = z at layout
    subst q z
    obtain ⟨xs,x,left⟩ := singleRun e i
    obtain ⟨ys,y,right⟩ := singleRun f j
    have equal := pairedRuns e buffers links pub packet headers left right
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    exact ⟨_,_,left.route,right.route,congrArg some (left.value.trans right.value.symm),equal⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.AppFrames.ARM64
