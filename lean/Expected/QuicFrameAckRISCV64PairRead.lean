import Expected.QuicFrameAckRISCV64Empty
import Expected.QuicFrameAckRISCV64PairRun

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def extraReadLog (a : Invocation) (rest : Children RAMMachine) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) :=
  (extraGuardLog a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (extraStageLog a.b cur wire).map Observation.step ++
        ([.step (callEvent a.b .extra),
          .nested .pair (.inr (.inr (.inr (.inl (pairLog a.b wire)))))] ++
         (extraStatusLog a.b).map Observation.step)

end Quic.FrameAck.RISCV64
