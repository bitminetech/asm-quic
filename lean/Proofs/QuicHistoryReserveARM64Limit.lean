import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Events

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false



def Budget (os : OS) (k : Public) : Part → Prop
  | .allocate => (allocEvents os k).length ≤ 1400
  | .release base want order => (freeEvents os k base want order).length ≤ 2400
  | _ => True

theorem eventLimit {os : OS} {k : Public} {z : Part} (h : Budget os k z) :
    (events os k z).length ≤ z.limit := by
  cases z <;> simp only [Budget,events,Part.limit,List.length_append,List.length_cons,List.length_nil] at h ⊢
  all_goals first | omega | (split <;> simp only [List.length_cons,List.length_nil] <;> omega)


end Quic.HistoryReserve.ARM64
