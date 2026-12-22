import Expected.QuicFrameAckRISCV64Walk

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def failedShort (b : Buffers) :=
  (truncLog b ++ (resultLog b ++ restoreLog b))

def failedRange (b : Buffers) :=
  (malformedLog b ++ (positionLog b ++ (resultLog b ++ restoreLog b)))

end Quic.FrameAck.RISCV64
