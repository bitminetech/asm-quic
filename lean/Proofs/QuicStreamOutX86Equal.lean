import Expected.QuicStreamOutX86Machine
import Proofs.QuicStreamOutLinked
import Proofs.QuicStreamOutClaim
import Proofs.QuicStreamOutX86Complete
import Proofs.QuicMayElicitX86Baseline
import Proofs.QuicVputX86_64Baseline
import Proofs.QuicStreamIndexX86
import Proofs.QuicStreamRefX86_64Equal
import Proofs.QuicRangesRemoveX86Baseline
import Proofs.QuicStreamFrameX86Equal
import Proofs.QuicElicitX86Baseline

noncomputable section
namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline (Equal)
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.MayElicit.X86Frame.linux_equal,Quic.Vput.X86_64.linux_equal,
      Quic.StreamIndex.X86_64.linux_equal,Quic.StreamRef.X86_64.linux_equal,
      Quic.RangesRemove.X86_64.linux_equal,Quic.Elicit.X86_64.linux_equal,
      Quic.StreamFrame.X86_64.linux_equal⟩
  | windows => exact ⟨Quic.MayElicit.X86Frame.windows_equal,Quic.Vput.X86_64.windows_equal,
      Quic.StreamIndex.X86_64.windows_equal,Quic.StreamRef.X86_64.windows_equal,
      Quic.RangesRemove.X86_64.windows_equal,Quic.Elicit.X86_64.windows_equal,
      Quic.StreamFrame.X86_64.windows_equal⟩
  | macos => exact ⟨Quic.MayElicit.X86Frame.macos_equal,Quic.Vput.X86_64.macos_equal,
      Quic.StreamIndex.X86_64.macos_equal,Quic.StreamRef.X86_64.macos_equal,
      Quic.RangesRemove.X86_64.macos_equal,Quic.Elicit.X86_64.macos_equal,
      Quic.StreamFrame.X86_64.macos_equal⟩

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
    exact ⟨e.geometry,h.footprint,⟨_,h.route,h.bound⟩,h.abi,congrArg some h.value,h.delivered,h.keep⟩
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
    have agree : WriterAgreement a b w :=
      ⟨buffers,links,pub,fun _ _ n hit => headers n hit.1 hit.2⟩
    have equal := pairedRuns agree packet left right
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    exact ⟨_,_,left.route,right.route,congrArg some (left.value.trans right.value.symm),equal⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.StreamOut.X86_64
