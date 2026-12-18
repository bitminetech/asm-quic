import Proofs.QuicPeerStreamRISCV64Return
import Proofs.QuicPeerStreamAnswer

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {v w : Address}


theorem Epilogue.store (e : Loaded load a) (c : Epilogue a m s)
    (ok : inside a.b.answer v 8) (frame : Framed a t)
    (eq : bytes a t = Quic.StreamFree.Registered.written (bytes a s) v w)
    (control : HasWord t 2 (frameBase a.b)) :
    Epilogue a m t := by
  refine ⟨frame,?_,?_,control⟩
  · rw [eq]; exact c.view.answer e.geometry ok _
  · rw [eq]
    apply c.spill.keep
    intro i hi
    exact answer_preserves e.geometry ok (save_cell e i hi).read _ _

end Quic.PeerStream.RISCV64
