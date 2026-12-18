import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentRISCV64TimerView

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.SetLossTimer (lossTimerOffset)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
variable {h : TimerReady a s} {e : Loaded load a} {es : List PTOPeriod.Event}


theorem TimerResult.control (r : TimerResult h e es t) (yes : a.x.eliciting) :
    Control a (placed a.b (original a) a.x.after) t := by
  have wr := r.frame
  have spill : Spill (saveBase a.b) (saved a) (bytes a t) := by
    apply timer_spill e.geometry (save_cell e) _ h.held.spill
    · exact wr
    · intro i hi
      change i < 13 at hi
      have cell := e.geometry.slot (n := 8) (save_position a i)
        (by rw [show Registered.frame .linuxRV = 128 by rfl]; omega)
        (by decide) (by omega)
      exact cell.2.1.symm ▸ Nat.le_add_right _ _
  have frame : Framed a t := ⟨r.fixed,fun v free =>
    (wr v (fun hit => (timer_allowed hit).elim free.1 free.2)).trans (h.held.frame.2 v free)⟩
  refine ⟨frame,r.view yes,spill,?_,?_,?_,?_⟩
  · exact r.abi.1.trans (congrArg some (BitVec.sub_zero _))
  · exact (r.abi.2.2 4).trans h.held.state
  · exact (r.abi.2.2 1).trans h.held.request
  · exact (r.abi.2.2 2).trans h.held.conn

end Quic.RecordSent.RISCV64
