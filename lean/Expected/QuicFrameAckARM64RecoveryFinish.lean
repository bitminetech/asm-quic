import Expected.QuicFrameAckARM64RecoveryRun
import Expected.QuicFrameAckRecoveryPost

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def recoveryLog (z : Recovery a) (es : RecoveryTrace) : List (Observation (children z).Log) :=
  (issueLog os a.b).map Observation.step ++
    ([.step (callEvent a.b .recover)] ++
      ([recoveryEvent z es] ++
        (successLog a.b ++ (positionLog os a.b ++
          (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step))

end Quic.FrameAck.ARM64
