import Expected.QuicOnAckKeepFrames

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
/-- Initial ring data and ownership of referenced queues along the portable
    ACK transitions. Later node fields and records are derived below. -/
structure SentStorage (b : Buffers) (q : Request) (rs : List Range) (r : Ring)
    (rows : List Receipt) (initial : Bytes) : Prop where
  node : NodeTable b initial
  view : RingView b initial r rows.length
  data : ∀ {i : Nat} {row : Receipt}, rows[i]? = some row → RowData b initial (slotPtr b r i) row
  live : ∀ {i : Nat} {row : Receipt}, rows[i]? = some row → row.occupied → LiveRow row
  rights : ∀ {i u row}, Retiring b q rs r rows initial i u → rows[i]? = some row →
    row.newly q.space rs → Nonempty (FrameRights b r i (markSlot b r i row u))

variable {b : Buffers} {q : Request} {rs : List Range} {r : Ring} {rows : List Receipt} {initial u : Bytes} {i : Nat} {row : Receipt}

end Quic.OnAck.Registered
