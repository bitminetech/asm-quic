import Expected.QuicFramesOutRISCV64Machine
import Proofs.QuicFramesOutLinked
import Proofs.QuicFramesOutClaim
import Proofs.QuicFramesOutRISCV64Paired
import Proofs.QuicAppPendingRISCV64Equal
import Proofs.QuicAckFrameRISCV64Equal
import Proofs.QuicSpaceRV
import Proofs.QuicMayElicitRVBaseline
import Proofs.QuicVputRISCV64Baseline
import Proofs.QuicVput2RVBaseline
import Proofs.QuicCopyRISCV64Baseline
import Proofs.QuicAddRefRISCV64Equal
import Proofs.QuicElicitRVBaseline
import Proofs.QuicAppFramesRISCV64Equal

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof : contracts := by
  exact ⟨Quic.AppPending.RISCV64.linux_equal, Quic.AckFrame.RISCV64.linux_equal,
      Quic.Space.RISCV64.linux_equal, Quic.MayElicit.RVImage.linux_equal,
      Quic.Vput.RISCV64.linux_equal, Quic.Vput2.RISCV64Entry.linux_equal,
      Quic.Copy.RISCV64.linux_equal, Quic.AddRef.RISCV64.linux_equal,
      Quic.Elicit.RISCV64.linux_equal, Quic.AppFrames.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ childProof
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,t,h⟩ := singleRun e g.images
    exact ⟨t,h.done.first,h.done.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,u,h⟩ := singleRun e g.images
    have eq := h.done.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.done.route,h.bound⟩,h.done.abi,h.done.value,h.done.delivered,h.done.keep⟩
  · intro l g t k d u e run f run' vis
    change Guest at g d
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
    exact ⟨_,_,left.done.route,right.done.route,left.done.value.trans right.done.value.symm,equal⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.FramesOut.RISCV64
