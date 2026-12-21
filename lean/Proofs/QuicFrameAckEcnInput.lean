import Proofs.QuicFrameAckSegment
import Proofs.QuicFrameAckAccumulator

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

theorem segmentInput {p : Profile} {b : Buffers} {x : Packet} {m : Bytes} {wire : Wire}
    (g : Geometry p b) (valid : x.Valid b m)
    (size : wire.length ≤ x.wire.length)
    (seg : Segment b m (pointer b x wire) (packetEnd b) wire) :
    packetIndex x wire ≤ b.stop ∧ bytesAt b m (packetIndex x wire) = wire := by
  have full := valid.length g
  have start := valid.ordered
  have len : b.stop - packetIndex x wire = wire.length := by unfold packetIndex;omega
  refine ⟨by unfold packetIndex;omega, List.ext_getElem ((bytesAt_length g).trans len) ?_⟩
  intro j hj hj'
  simp only [bytesAt,Vget.wireBytes,List.getElem_map,List.getElem_range]
  exact (congrArg (fun z : UInt8 => UInt8.ofBitVec z.toBitVec) (seg.data j hj')).trans (by rfl)

end Quic.FrameAck.Registered
