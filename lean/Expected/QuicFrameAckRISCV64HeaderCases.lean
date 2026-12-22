import Expected.QuicFrameAckRISCV64HeaderCheck
import Expected.QuicFrameAckRISCV64Truncated

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

variable {a : Invocation}

def checkedLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :=
  headerLog a x rest ++ (headerCheck a.b).map Observation.step

def shortLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :=
  checkedLog a x rest ++ (truncLog a.b ++ (resultLog a.b ++ restoreLog a.b)).map Observation.step

end Quic.FrameAck.RISCV64
