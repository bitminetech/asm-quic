import Expected.QuicHistoryReserveLinked

namespace Quic.HistoryReserve.Registered
open Quic.Put24.Contract (Load Profile)
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

theorem linked (p : Profile) : bound p = true := by
  cases p <;> decide +kernel

theorem allocatorRegistered (p : Profile) : allocEdge p ∈ HeapAlloc.Registered.edges p := by
  cases p <;> exact List.getLast_mem (by decide)

theorem releaseRegistered (p : Profile) : freeEdge p ∈ HeapFree.Registered.edges p := by
  cases p <;> exact List.getLast_mem (by decide)

theorem nestedPC {p : Profile} {l child : Load p} {c : Child}
    (origin : l.linkedEntry = entry p) (same : SameImage l c child) :
    child.actualCall = l.actualEntry + BitVec.ofNat 64 (branch p c).offset ∧
    child.actualEntry = l.actualEntry - (entry p - target p c) := by
  rw [child.callIdentity,child.entryIdentity,l.entryIdentity,origin,same.1,same.2.1,same.2.2,callPC]
  constructor <;> bv_omega

end Quic.HistoryReserve.Registered
