import Expected.QuicFrameAckRISCV64Prepare

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstStageLog (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  firstPrepareLog b wire ++
    (copyLog (byteLog .first b cur) 0 (window .first wire).length ++ firstArgumentsLog b)

def extraStageLog (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  extraPrepareLog b wire ++
    (copyLog (byteLog .extra b cur) 0 (window .extra wire).length ++ extraArgumentsLog b)

end Quic.FrameAck.RISCV64
