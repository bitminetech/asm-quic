import Expected.QuicRingTidyARM64Lease
import Proofs.QuicRingTidyLease
import Proofs.QuicRingTidyReference
import Proofs.QuicRingTidyARM64

namespace Quic.RingTidy.ARM64

open Arm64

theorem observed_data_lease : ObservedDataLeaseExpected := by
  intro base s metadataExtent recordsExtent entry layout
  obtain ⟨events, after, fetched, returned, _, _, _, _, _, _, _, _, reads, writes, _⟩ :=
    trace_execution base s entry
  obtain ⟨_, _, _, _, _, bounded, _⟩ := scan_matches_reference (slotLive s)
    (word s 0).toNat (word s 8).toNat (word s 16).toNat layout.headBound
  have leases := data_lease (metadata s) (records s) metadataExtent recordsExtent
    (word s 0).toNat (word s 8).toNat (word s 16).toNat _ none layout bounded
  refine ⟨events, after, fetched, returned, ?_, writes.symm ▸ leases.2⟩
  rw [reads]
  simpa only [AccessShape, Option.toList_none, List.map_nil, List.append_nil, readTrace,
    slotInfoAddress, BitVec.add_comm (records s)] using leases.1

end Quic.RingTidy.ARM64
