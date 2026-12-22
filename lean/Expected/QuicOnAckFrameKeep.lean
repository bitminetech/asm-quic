import Expected.QuicOnAckBorrow

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.DetectLoss.Registered (Ring)
open Quic.RecordGone.Registered (FrameData)
open Quic.RefAcked (action)
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

variable {m u : Bytes} {ps freed : List Nat} {r : Ring} {f : RecordGone.FrameCall} {c : RecordGone.Registered.Buffers}

structure References (d : FrameData c m f) (r : Ring) : Prop where
  resident : RingLoan d.heap [] r
  separate : ∀ {ps q}, action m f.reference = .stream q →
    ∀ h : Heap m c.extent, StreamAdvance.Queue h q.stream ps → RingLoan d.heap ps r

end Quic.OnAck.Registered
