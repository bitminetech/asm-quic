import Proofs.QuicRoomRISCV64
import Proofs.QuicActionRISCV64Equal
import Proofs.QuicConnHandleRV
import Proofs.QuicStreamHandleRVCall
import Proofs.QuicCopyRISCV64Baseline
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicStreamCreditRISCV64Equal
import Proofs.QuicStreamFreeRISCV64
import Proofs.QuicStreamTellLinked
import Proofs.QuicStreamTellRISCV64Paired

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

theorem childProof : contracts := by
  exact ⟨Quic.Room.RISCV64.linux_equal,
      Quic.Action.RISCV64.linux_equal,
      Quic.ConnHandle.RISCV64.linux_equal,
      Quic.StreamHandle.RISCV64.linux_equal,
      Quic.Copy.RISCV64.linux_equal,
      Quic.HeapFree.RISCV64.linux_equal,
      Quic.StreamCredit.RISCV64.linux_equal,
      Quic.StreamFree.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ (childProof)
  · intro l g e
    change Guest at g
    change Loaded l g.invocation at e
    obtain ⟨_,t,_,h⟩ := complete g.input e g.images
    exact ⟨t,h.first e⟩
  · intro l g t e run
    change Guest at g
    change RAMMachine at t
    change Loaded l g.invocation at e
    obtain ⟨log,u,dst,h⟩ := complete g.input e g.images
    have eq := (h.first e).2 t run
    subst t
    have out := h.result
    exact ⟨e.geometry,⟨log,h.route,h.bound⟩,out.abi,out.status,
      delivery e.geometry out.list out.flag h.changes,g.input.accounted out.list,out.list.keep out.flag⟩
  · intro l g t k d u e run f run' vis
    change Guest at g d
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
    exact ⟨_,_,left.route,right.route,(left.result.status.trans right.result.status.symm),equal⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.StreamTell.RISCV64
