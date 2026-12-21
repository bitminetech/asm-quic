import Proofs.QuicRoomARM64
import Proofs.QuicActionARM64Equal
import Proofs.QuicConnHandleARM64
import Proofs.QuicStreamHandleARM64Call
import Proofs.QuicCopyARM64Baseline
import Proofs.QuicHeapFreeARM64
import Proofs.QuicStreamCreditARM64Equal
import Proofs.QuicStreamFreeARM64
import Proofs.QuicStreamTellLinked
import Proofs.QuicStreamTellARM64Paired

noncomputable section
namespace Quic.StreamTell.ARM64
open Quic.Baseline (Equal)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.Room.ARM64.linux_equal,
      Quic.Action.ARM64.linux_equal,
      Quic.ConnHandle.ARM64.linux_equal,
      Quic.StreamHandle.ARM64.linux_equal,
      Quic.Copy.ARM64.linux_equal,
      Quic.HeapFree.ARM64.linux_equal,
      Quic.StreamCredit.ARM64.linux_equal,
      Quic.StreamFree.ARM64.linux_equal⟩
  | windows => exact ⟨Quic.Room.ARM64.windows_equal,
      Quic.Action.ARM64.windows_equal,
      Quic.ConnHandle.ARM64.windows_equal,
      Quic.StreamHandle.ARM64.windows_equal,
      Quic.Copy.ARM64.windows_equal,
      Quic.HeapFree.ARM64.windows_equal,
      Quic.StreamCredit.ARM64.windows_equal,
      Quic.StreamFree.ARM64.windows_equal⟩
  | macos => exact ⟨Quic.Room.ARM64.macos_equal,
      Quic.Action.ARM64.macos_equal,
      Quic.ConnHandle.ARM64.macos_equal,
      Quic.StreamHandle.ARM64.macos_equal,
      Quic.Copy.ARM64.macos_equal,
      Quic.HeapFree.ARM64.macos_equal,
      Quic.StreamCredit.ARM64.macos_equal,
      Quic.StreamFree.ARM64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    change Guest os at g
    change Loaded l g.invocation at e
    obtain ⟨_,t,_,h⟩ := complete g.input e g.images
    exact ⟨t,h.first e⟩
  · intro l g t e run
    change Guest os at g
    change Arm64.State at t
    change Loaded l g.invocation at e
    obtain ⟨log,u,dst,h⟩ := complete g.input e g.images
    have eq := (h.first e).2 t run
    subst t
    have out := h.result
    exact ⟨e.geometry,⟨log,h.route,h.bound⟩,out.abi,congrArg some out.status,
      delivery e.geometry out.list out.flag h.changes,g.input.accounted out.list,out.list.keep out.flag⟩
  · intro l g t k d u e run f run' vis
    change Guest os at g d
    obtain ⟨a,i,j,z,in1⟩ := g
    obtain ⟨b,i',j',z',in2⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨same,links,inner,deps,send,top,q,state⟩ := vis
    change i = i' at inner
    change j = j' at deps
    subst i' j'
    obtain ⟨xs,x,_,left⟩ := complete in1 e z
    obtain ⟨ys,y,_,right⟩ := complete in2 f z'
    have equal := pairedRuns same links send (sameHeap in1 in2 top) q state left right
    have eq := (left.first e).2 t run
    have eq' := (right.first f).2 u run'
    subst t u
    exact ⟨_,_,left.route,right.route,congrArg some (left.result.status.trans right.result.status.symm),equal⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.StreamTell.ARM64
