import Expected.QuicStreamLostImages
import Proofs.QuicStreamLostHandoff

namespace Quic.StreamLost.Linked
open Quic.Put24.Contract (Profile Load)
open Quic.Baseline (Address)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

theorem registered (p : Profile) : Registered p := by
  constructor
  · cases p <;> decide +kernel
  · cases p <;> exact .tail _ (.tail _ (.head _))

end Quic.StreamLost.Linked
