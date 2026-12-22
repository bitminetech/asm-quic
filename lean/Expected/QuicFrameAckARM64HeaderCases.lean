import Expected.QuicFrameAckARM64HeaderCheck
import Expected.QuicFrameAckARM64Truncated

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def checkedLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :=
  headerLog a x rest ++ (headerCheck a.b).map Observation.step

def shortLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :=
  checkedLog a x rest ++ (truncLog a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step

end Quic.FrameAck.ARM64
