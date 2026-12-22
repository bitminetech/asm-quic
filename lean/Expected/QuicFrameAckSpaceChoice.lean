import Expected.QuicFrameAckSpaceLink

namespace Quic.FrameAck.Registered

open Quic.Baseline
def selectSpace (q : Input) : SpaceID :=
  if q.space = 0 then .initial else if q.space = 1 then .handshake else .application

end Quic.FrameAck.Registered
