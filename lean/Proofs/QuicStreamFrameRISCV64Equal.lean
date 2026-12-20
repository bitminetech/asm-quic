import Expected.QuicStreamFrameRISCV64Machine
import Proofs.QuicStreamFrameLinked
import Proofs.QuicStreamFrameClaim
import Proofs.QuicStreamFrameRISCV64Complete
import Proofs.QuicMayElicitRVBaseline
import Proofs.QuicVputRISCV64Baseline
import Proofs.QuicVput2RVBaseline
import Proofs.QuicStreamReadRVEqual
import Proofs.QuicAddRefRISCV64Equal
import Proofs.QuicElicitRVBaseline

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof : contracts := by
  exact ⟨Quic.MayElicit.RVImage.linux_equal,Quic.Vput.RISCV64.linux_equal,
      Quic.Vput2.RISCV64Entry.linux_equal,Quic.StreamRead.RISCV64.linux_equal,
      Quic.AddRef.RISCV64.linux_equal,Quic.Elicit.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ childProof
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,_,⟨t,h⟩,_⟩ := singleRun e g.images
    exact ⟨t,h.first,h.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,_,⟨u,h⟩,bound⟩ := singleRun e g.images
    have eq := h.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.route,bound⟩,h.abi,h.value,h.effect⟩
  · intro l g t k d u e run f run' vis
    change Guest at g d
    obtain ⟨a,r,i⟩ := g
    obtain ⟨b,q,j⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨same,layout,links,agree⟩ := vis
    change r = q at same
    subst q
    obtain ⟨log,x,y,left,right,pub⟩ := pairedRuns e f i j layout links agree
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    obtain ⟨code,report,packet⟩ := pub.metadata
    have val := congrArg (fun n => some (BitVec.ofNat 64 n)) code
    have sx : x.regs.get? .x10 = some (BitVec.ofNat 64 (answer a.b (bytes a a.initial)).status) := left.value
    have sy : y.regs.get? .x10 = some (BitVec.ofNat 64 (answer b.b (bytes b b.initial)).status) := right.value
    exact ⟨log,log,left.route,right.route,sx.trans (val.trans sy.symm),report,packet,rfl⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.StreamFrame.RISCV64
