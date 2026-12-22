import Expected.QuicFrameAckRISCV64Advance

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def firstParsedLog (a : Invocation) (rest : Children RAMMachine) (cur : Address) (wire : Wire) :=
  firstReadLog a rest cur wire ++
    ((match Quic.FrameAck.decode wire with
      | none => firstEmptyLog a.b
      | some _ => firstAdvanceLog a.b) ++ firstPointerLog a.b).map Observation.step

end Quic.FrameAck.RISCV64
