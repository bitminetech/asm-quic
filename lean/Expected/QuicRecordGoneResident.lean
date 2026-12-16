import Expected.QuicRecordGoneContract

namespace Quic.RecordGone.Registered

/-- The occupied sent ring is a heap allocation, beyond the connection
    and stream tables. This is the lower bound needed when a frame handler
    updates a stream and the loop rereads SR_SPACE from the record. -/
def Resident {mem : Bytes} {p : Buffers} (data : Input mem p) :=
  ∀ {i freed m f} (prev : Progress p.extent (stateBytes mem p) (requestBytes mem p) i freed m)
    (atIndex : (frameCalls (stateBytes mem p) (request (requestBytes mem p)))[i]? = some f),
    (data.frame prev atIndex).layout.heapOffset ≤ (request (requestBytes mem p)).record

end Quic.RecordGone.Registered