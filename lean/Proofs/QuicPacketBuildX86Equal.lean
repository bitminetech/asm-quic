import Expected.QuicPacketBuildX86Machine
import Proofs.QuicSpaceX86
import Proofs.QuicZeroX86Baseline
import Proofs.QuicVputX86_64Baseline
import Proofs.QuicFramesOutX86Equal
import Proofs.QuicPacketBuildLinked
import Proofs.QuicPacketBuildClaim
import Proofs.QuicPacketBuildX86Paired

noncomputable section
namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline (Equal)
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.Space.X86_64.linux_equal, Quic.Zero.X86_64.linux_equal,
      Quic.Vput.X86_64.linux_equal, Quic.FramesOut.X86_64.linux_equal⟩
  | windows => exact ⟨Quic.Space.X86_64.windows_equal, Quic.Zero.X86_64.windows_equal,
      Quic.Vput.X86_64.windows_equal, Quic.FramesOut.X86_64.windows_equal⟩
  | macos => exact ⟨Quic.Space.X86_64.macos_equal, Quic.Zero.X86_64.macos_equal,
      Quic.Vput.X86_64.macos_equal, Quic.FramesOut.X86_64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,t,h⟩ := complete e g.images
    exact ⟨t,h.first,h.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,u,h⟩ := complete e g.images
    have eq := h.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.run,h.bound⟩,h.returned,congrArg some h.status,h.sent.delivered,h.sent.keep⟩
  · intro l g t k d u e run f run' vis
    change Guest os at g d
    obtain ⟨a,w,i⟩ := g
    obtain ⟨b,z,j⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨layout,buffers,links,pub,schedule,headers⟩ := vis
    change w = z at layout
    subst z
    obtain ⟨xs,x,left⟩ := complete e i
    obtain ⟨ys,y,right⟩ := complete f j
    have equal := pairedRuns e f links buffers pub schedule headers left right
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    exact ⟨_,_,left.run,right.run,congrArg some (left.status.trans right.status.symm),equal⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.PacketBuild.X86_64
