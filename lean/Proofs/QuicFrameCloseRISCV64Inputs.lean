import Proofs.QuicFrameCloseRISCV64StoreFold
import Proofs.QuicFrameCloseDrainInputs
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem drainInputs (e : Loaded load a) (h : DrainReady a s) {code : Address}
    (value : wordAt (bytes a s) (a.b.peer .linuxRV) = code) :
    DrainInputs .linuxRV a.b (original a) code (fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8) := by
  apply inputsOfView e.geometry h.held.view h.held.frame.2 value
  intro v fit
  exact mappedWord (a := a) (s := s) fit rfl

theorem lifeAtEntry (h : DrainReady a s) {code : Address} (i : DrainInputs .linuxRV a.b (original a) code (fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8)) :
    Quic.ConnDrain.RISCV64.lifecycle (drainState a s).placement (drainState a s).call = (snapshot a.b (original a)).state := by
  exact i.state

end Quic.FrameClose.RISCV64
