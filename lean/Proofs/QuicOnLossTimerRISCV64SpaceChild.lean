import Proofs.QuicOnLossTimerRISCV64Live
import Proofs.QuicSpaceRV
import Expected.QuicOnLossTimerRISCV64SpaceRun
import Proofs.QuicOnLossTimerSpaceLink
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem Loaded.bound (e : Loaded load a) : Bound load a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

variable {es : List Space.Registered.TraceEvent}
theorem SpaceRun.raw (h : SpaceRun a load s es t) : spaceRaw s t := by
  obtain ⟨c,_,_,_,run⟩ := h
  exact run.2.1

theorem spaceRaw_unique {u : RAMMachine} (left : spaceRaw s t) (right : spaceRaw s u) :
    t = u := by
  unfold spaceRaw at left right
  have same := left.symm.trans right
  cases same
  rfl


end Quic.OnLossTimer.RISCV64
