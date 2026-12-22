import Expected.QuicFrameAckRISCV64Advance
import Expected.QuicFrameAckRISCV64PairRead

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def extraParsedLog (a : Invocation) (rest : Children RAMMachine) (cur : Address) (wire : Wire) :=
  extraReadLog a rest cur wire ++
    ((match V2.reference wire with
      | .error _ => extraEmptyLog a.b
      | .ok _ => extraAdvanceLog a.b) ++ extraPointerLog a.b).map Observation.step

end Quic.FrameAck.RISCV64
