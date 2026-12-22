import Expected.QuicOnAckBranch
import Expected.QuicOnAckReadWord
import Expected.QuicSpaceImages

namespace Quic.OnAck.Registered
open Quic.Baseline
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

inductive SpaceID where
  | initial
  | handshake
  | application
  | evidence

namespace SpaceID

def call : SpaceID → Call
  | .evidence => .evidence
  | _ => .choose

def value : SpaceID → Address
  | .initial => 0
  | .application => 2
  | .handshake | .evidence => 1

def offset : SpaceID → Address
  | .initial => 344
  | .application => 1336
  | .handshake | .evidence => 840

end SpaceID

end Quic.OnAck.Registered
