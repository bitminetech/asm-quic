import Expected.QuicFrameAckRISCV64RowBack

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

variable {x : Packet} {wire tail : Wire}

def gapLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) (wire : Wire) :=
  extraParsedLog a rest (pointer a.b x wire) wire ++
    (match V2.reference wire with
      | .error _ => []
      | .ok _ => (gapGuardLog a.b).map Observation.step)

end Quic.FrameAck.RISCV64
