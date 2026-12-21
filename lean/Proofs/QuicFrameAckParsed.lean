import Proofs.QuicFrameAckDelivery
import Proofs.QuicFrameAckAccumulator

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

def parsed (x : Packet) (delay : Nat) (rs : List Range) :=
  { baseRequest x delay with ranges := rs.reverse }

theorem ackStorage {p : Profile} {b : Buffers} {m t : Bytes} {d delay : Nat} {x : Packet}
    {rs : List Range} {xs : Slots} (off : ackAt p = d)
    (h : Working p b m t
      ((d+24,BitVec.ofNat 64 (delayMicros delay x.exponent.toNat))::
       (d+16,BitVec.ofNat 64 rs.length)::(d+8,x.q.space)::(d,BitVec.ofNat 64 b.conn)::xs)
      (rows rs ++ retained x delay)) :
    Working p b m t (ackWords p b (parsed x delay rs) ++ xs)
      (rows (parsed x delay rs).ranges.reverse ++ retained x delay) := by
  simpa only [ackWords,off,parsed,baseRequest,List.length_reverse,BitVec.ofNat_toNat,
    List.reverse_reverse,List.cons_append,List.nil_append] using h

end Quic.FrameAck.Registered
