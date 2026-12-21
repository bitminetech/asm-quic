import Reference.QuicStreamTell

namespace Quic.StreamTell

/-- Project secret byte strings and values copied into action bodies to
    zeroes. Queue geometry, stream progress and flow-control decisions
    remain public. -/
def Segment.mask (x : Segment) := {x with data := List.replicate x.data.length 0}

def Notice.mask : Notice → Notice
  | .opened .. => .opened 0 0
  | .data xs => .data (List.replicate xs.length 0)
  | .reset .. => .reset 0
  | n => n

def Request.mask (q : Request) := {q with stream := 0, connection := 0, tag := 0, code := 0}

def State.mask (s : State) :=
  {s with queue := s.queue.map Segment.mask, actions := s.actions.map Notice.mask}

end Quic.StreamTell
