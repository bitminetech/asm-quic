import Expected.QuicFrameAckARM64PairGrant

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS}

def pairLoad (os : OS) : Load os.profile → Load (pairOS os).profile := by
  cases os <;> exact id

end Quic.FrameAck.ARM64
