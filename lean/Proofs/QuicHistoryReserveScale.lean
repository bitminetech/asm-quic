import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveSpill

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

theorem scaleBytes (d : Data p) :
    BitVec.ofNat 64 (d.key.g.slots+d.key.g.count) * 24 = BitVec.ofNat 64 (requestBytes d.a) := by
  have eq : 24*(d.key.g.slots+d.key.g.count) = requestBytes d.a := publicRequest d.l
  rw [← eq,Nat.mul_comm,BitVec.ofNat_mul];rfl

theorem scaledFits (d : Data p) (small : d.a.requestSlots ≤ d.a.heap.bytes) :
    (BitVec.ofNat 64 (requestBytes d.a)).toNat = requestBytes d.a := by
  have := requestBound d.l small
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Quic.HistoryReserve.Registered
