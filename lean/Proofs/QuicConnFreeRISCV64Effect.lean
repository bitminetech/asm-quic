import Proofs.QuicConnFreeRISCV64Entry
import Proofs.QuicConnFreeResult
import Proofs.QuicStreamDropRISCV64Release
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.Registered (returnPC)
open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap viewAfter)
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem Framed.after_heap {m : Bytes} (f : Framed a s)
    (r : ResidentFrame a.footprint s t) (h : Updated (buffers a) (bytes a s) (bytes a t) m) :
    Framed a t :=
  ⟨f.1.trans r, fun v hv => (h.outside v hv.1).trans (f.2 v hv)⟩

theorem callee_check {rx : Site} {child : Quic.HeapFree.RISCV64.Invocation}
    (h : Quic.HeapFree.RISCV64.LoadedEntry (a.calls.heap rx) child)
    (initial : child.initial = s) (extent : child.extent = a.extent)
    (physical : child.physical = a.physical) (footprint : child.footprint = a.footprint) :
    check a .heap s := by
  intro _
  refine ⟨child,initial,extent,physical,footprint,?_⟩
  exact Or.inl ⟨rx,h⟩

end Quic.ConnFree.RISCV64
