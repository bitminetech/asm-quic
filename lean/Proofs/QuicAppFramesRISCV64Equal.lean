import Expected.QuicAppFramesRISCV64Machine
import Proofs.QuicAppFramesLinked
import Proofs.QuicAppFramesClaim
import Proofs.QuicAppFramesRISCV64Paired
import Proofs.QuicMayElicitRVBaseline
import Proofs.QuicVputRISCV64Baseline
import Proofs.QuicStreamAtRV
import Proofs.QuicAddRefRISCV64Equal
import Proofs.QuicStreamOutRISCV64Equal
import Proofs.QuicElicitRVBaseline

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof : contracts := by
  exact ⟨Quic.MayElicit.RVImage.linux_equal,Quic.Vput.RISCV64.linux_equal,
      Quic.StreamAt.RISCV64.linux_equal,Quic.AddRef.RISCV64.linux_equal,
      Quic.Elicit.RISCV64.linux_equal,
      Quic.StreamOut.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ childProof
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,t,h⟩ := singleRun e g.images
    exact ⟨t,h.first,h.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,u,h⟩ := singleRun e g.images
    have eq := h.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.route,h.bound⟩,h.abi,h.value,h.delivered,h.keep⟩
  · intro l g t k d u e run f run' vis
    change Guest at g d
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
    exact ⟨_,_,left.route,right.route,left.value.trans right.value.symm,equal⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.AppFrames.RISCV64
