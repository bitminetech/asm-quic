import Expected.QuicFrameAckRISCV64RecoveryRun
import Expected.QuicFrameAckRecoveryPost

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def recoveryLog (z : Recovery a) (es : RecoveryTrace) : List (Observation (children z).Log) :=
  (issueLog a.b).map Observation.step ++
    ([.step (callEvent a.b .recover)] ++
      ([recoveryEvent z es] ++
        (successLog a.b ++ (positionLog a.b ++
          (resultLog a.b ++ restoreLog a.b))).map Observation.step))

end Quic.FrameAck.RISCV64
