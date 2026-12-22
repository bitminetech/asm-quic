import Expected.QuicFrameAckRISCV64ReturnCases
import Expected.QuicFrameAckRISCV64Sent

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

variable {a : Invocation}

def testedLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  selectedLog a x rest ++ (sentLog (selectSpace x.q) a.b).map Observation.step

def unsentLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  testedLog a x rest ++ (violationLog a.b ++ (positionLog a.b ++
    (resultLog a.b ++ restoreLog a.b))).map Observation.step

end Quic.FrameAck.RISCV64
