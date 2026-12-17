import Proofs.QuicConnFreeRISCV64Effect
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

open Quic.StreamFree (shape)

theorem zero_path (e : Loaded load a) (ok : check a .heap s)
    {rx : Site} (run : Quic.HeapFree.RISCV64.Steps (buffers a).heapEntry
      (Quic.HeapFree.RISCV64.zeroTrace (heapArgs (buffers a) rx)) s t) :
    Runs a (Quic.HeapFree.RISCV64.zeroTrace (heapArgs (buffers a) rx)) s t := by
  refine heap_steps e run (fun _ _ _ _ => ok) ?_
  simp [heapArgs, Quic.HeapFree.RISCV64.zeroTrace, Quic.HeapFree.RISCV64.offsetTrace, Quic.HeapFree.RISCV64.returnTrace, Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.plain, Quic.HeapFree.RISCV64.address]

end Quic.ConnFree.RISCV64
