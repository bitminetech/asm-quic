import Expected.QuicFrameAckAccumulator
import Expected.QuicFrameAckRISCV64Seed

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def loopStartLog (a : Invocation) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children RAMMachine) :=
  limitedLog a x delay suffix rest ++ (seedLog a.b).map Observation.step

end Quic.FrameAck.RISCV64
