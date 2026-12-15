import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveScale

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc

theorem heapLimit (d : Data p) : d.a.heap.bytes ≤ 2^40 := by
  rw [d.l.resources.region]
  exact block_le_block.mpr d.l.resources.high

theorem capacityLimit (d : Data p) : d.key.g.capacity ≤ 2^40 := by
  have := (oldBounds d.l).2.1
  have := heapLimit d
  change d.a.history.capacity ≤ _
  omega

abbrev stays (d : Data p) := d.key.g.slots + d.key.g.count ≤ d.key.g.capacity

theorem staysIff (d : Data p) : stays d ↔ ¬ needsReplacement d.a := by
  change d.a.requestSlots + (geometry d.l).count ≤ d.a.history.capacity ↔ _
  rw [(scanCount d.l).1,← Nat.not_lt]
  rfl

theorem capacityTest (d : Data p) (small : d.a.requestSlots ≤ d.a.heap.bytes) :
    (BitVec.ofNat 64 (d.key.g.slots + d.key.g.count)).toNat ≤
      (BitVec.ofNat 64 d.key.g.capacity).toNat ↔ stays d := by
  have bound := requestBound d.l small
  have eq : 24*(d.key.g.slots+d.key.g.count) = requestBytes d.a := publicRequest d.l
  have cap := capacityLimit d
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

end Quic.HistoryReserve.Registered
