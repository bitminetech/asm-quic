import Expected.QuicFrameAckX86PairGrant

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS}

def pairLoad (os : OS) : Load os.profile → Load (pairOS os).profile := by
  cases os <;> exact id

end Quic.FrameAck.X86_64
