import Proofs.QuicFrameStreamEquiv
import Expected.QuicFrameStreamRISCV64Machine
import Proofs.QuicFrameStreamRISCV64Issue

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem sameRun {h : Header} (x : OnStreamFrame.Registered.Resources (a.b.receiver h) (mappedBytesView a.physical s)) :
    (children a).run .receiver s t ↔
      OnStreamFrame.Registered.First Quic.OnStreamFrame.RISCV64.engine .linuxRV (a.b.receiver h)
        (Quic.OnStreamFrame.RISCV64.children (invoke a s h x)) s t := by
  refine receiverEquiv (by rfl) (by rfl) (by intro k; cases k <;> rfl) ?_
  intro k u v
  cases k with
  | limits => rfl
  | peer => exact peerEquiv (by rfl) (by rfl) (by intro j; cases j <;> rfl) (by intro j _ _; cases j <;> rfl)
  | segment =>
    apply exists_congr
    intro input
    exact segmentEquiv (by rfl) (by rfl) (by intro j; cases j <;> rfl) (by intro j _ _; cases j <;> rfl)

end Quic.FrameStream.RISCV64
