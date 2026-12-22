import Expected.QuicFrameAckRISCV64Arithmetic
import Expected.QuicFrameAckRISCV64ThroughSent

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def readDelayLog (b : Buffers) : List Event :=
  [⟨address b.entry 120,fetchWidth (address b.entry 120) 120,[(.read,workAt b 80,8)]⟩,
   ⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[(.read,workAt b 72,8)]⟩,
   ⟨address b.entry 128,fetchWidth (address b.entry 128) 128,[]⟩,
   ⟨address b.entry 132,fetchWidth (address b.entry 132) 132,[(.read,b.connection+2088,8)]⟩]

end Quic.FrameAck.RISCV64
