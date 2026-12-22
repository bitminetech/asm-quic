import Expected.QuicFrameAckRISCV64ReadDelay

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def writeDelayLog (b : Buffers) : List Event :=
  [⟨address b.entry 150,fetchWidth (address b.entry 150) 150,[(.write,workAt b 88,8)]⟩]

end Quic.FrameAck.RISCV64
