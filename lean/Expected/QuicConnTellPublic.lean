import Reference.QuicConnTell
import Expected.QuicStreamTellPublic

namespace Quic.ConnTell

def Request.mask (q : Request) : Request :=
  {q with
    connection := 0, tag := 0, socket := 0, reason := 0, error := 0,
    address := List.replicate q.address.length 0, key := List.replicate q.key.length 0}

def Stream.mask (x : Stream) : Stream :=
  {x with handle := 0, tag := 0, code := 0, queue := x.queue.map StreamTell.Segment.mask}

def Report.schedule (r : Report) :=
  (r.cursor, r.bytes.length, r.visits.map fun (i,s) => (i,s.mask))

end Quic.ConnTell
