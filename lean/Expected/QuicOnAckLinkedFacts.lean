import Expected.QuicCCAckedRFCContract
import Expected.QuicDetectLossImages
import Expected.QuicOnAckLinked
import Expected.QuicRTTSampleContract
import Expected.QuicRecordAtContract
import Expected.QuicRecordGoneArtifact
import Expected.QuicRingTidyLinked
import Expected.QuicSetLossTimerRFCArtifact
import Expected.QuicSpaceImages
import Expected.QuicTPReadLinked

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def timerProfile : Profile → PTOPeriod.Linked.Profile
  | .linuxArm => .linuxArm
  | .windowsArm => .windowsArm
  | .macosArm => .macosArm
  | .linuxX86 => .linuxX86
  | .windowsX86 => .windowsX86
  | .macosX86 => .macosX86
  | .linuxRV => .linuxRV

end Quic.OnAck.Registered
