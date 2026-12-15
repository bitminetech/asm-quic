import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Events
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000



open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

def Budget (k : Public) : Part → Prop
  | .allocate => (allocEvents k).length ≤ 1400
  | .release base want order => (freeEvents k base want order).length ≤ 2400
  | _ => True

theorem eventLimit {k : Public} {z : Part} (h : Budget k z) :
    (events k z).length ≤ z.limit := by
  cases z <;> simp only [Budget,events,Part.limit,List.length_append,List.length_cons,List.length_nil] at h ⊢
  all_goals first | omega | (split <;> simp only [List.length_cons,List.length_nil] <;> omega)

end Quic.HistoryReserve.RVBody
