import Expected.QuicPacketBuildRISCV64Machine
import Proofs.QuicSpaceRV
import Proofs.QuicZeroRISCV64Baseline
import Proofs.QuicVputRISCV64Baseline
import Proofs.QuicFramesOutRISCV64Equal
import Proofs.QuicPacketBuildLinked
import Proofs.QuicPacketBuildClaim
import Proofs.QuicPacketBuildRISCV64Paired

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof : contracts := by
  exact ⟨Quic.Space.RISCV64.linux_equal, Quic.Zero.RISCV64.linux_equal,
      Quic.Vput.RISCV64.linux_equal, Quic.FramesOut.RISCV64.linux_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ childProof
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,t,h⟩ := complete e g.images
    exact ⟨t,h.first,h.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,u,h⟩ := complete e g.images
    have eq := h.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.run,h.bound⟩,h.returned,h.status,h.sent.delivered,h.sent.keep⟩
  · intro l g t k d u e run f run' vis
    change Guest at g d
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
    exact ⟨_,_,left.run,right.run,left.status.trans right.status.symm,equal⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.PacketBuild.RISCV64
