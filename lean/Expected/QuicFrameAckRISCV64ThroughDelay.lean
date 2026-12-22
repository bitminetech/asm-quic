import Expected.QuicFrameAckRISCV64WriteDelay

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

variable {a : Invocation}

def scaledLog (a : Invocation) (x : Packet) (delay : Nat) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  testedLog a x rest ++ ((readDelayLog a.b).map Observation.step ++
    ((arithmeticLog a.b (BitVec.ofNat 64 delay) x.exponent).map Observation.step ++
      (writeDelayLog a.b).map Observation.step))

end Quic.FrameAck.RISCV64
