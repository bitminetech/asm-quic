import Models.QuicHistoryReserveRISCV64
noncomputable section
namespace Quic.HistoryReserve.RVBody

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem partition : PartitionExpected := by
  unfold PartitionExpected
  decide +kernel

theorem linked : bytes.map UInt8.ofBitVec = Linked.rvBytes ∧
    sites.map Site.offset = Linked.rvOffsets := by
  decide +kernel

end Quic.HistoryReserve.RVBody
