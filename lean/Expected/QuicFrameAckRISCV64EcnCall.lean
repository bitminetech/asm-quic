import Expected.QuicFrameAckRISCV64EcnPrep

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

variable {a : Invocation}

def ecnCallLog (a : Invocation) (i : Nat) (wire : Wire) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnPrepLog a.b).map Observation.step ++
    [.step (callEvent a.b .ecn),.nested .triple (.inl (decoderTrace a .ecn i wire))]

end Quic.FrameAck.RISCV64
