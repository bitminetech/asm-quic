import Expected.QuicFrameAckRISCV64EcnBack

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def ecnLog (a : Invocation) (x : Packet) (wire : Wire) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnTestLog a.b).map Observation.step ++
    if x.ecn then
      ecnCallLog a (packetIndex x wire) wire rest ++
        ((ecnCheck a.b).map Observation.step ++
          match triple wire with
          | none => []
          | some _ => (ecnBackLog a.b).map Observation.step)
    else []

end Quic.FrameAck.RISCV64
