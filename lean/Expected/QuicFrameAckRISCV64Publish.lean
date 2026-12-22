import Expected.QuicFrameAckOutput
import Expected.QuicFrameAckRISCV64Ready
import Expected.QuicFrameAckRISCV64Setup

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

open Quic.HeapFree.Registered (Event)
def resultLog (b : Buffers) : List Event :=
  [⟨address b.entry 494,fetchWidth (address b.entry 494) 494,[(.read,cell .linuxRV b 224,8)]⟩,
   ⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[(.write,b.result,8)]⟩,
   ⟨address b.entry 500,fetchWidth (address b.entry 500) 500,[(.write,b.result+8,8)]⟩,
   ⟨address b.entry 504,fetchWidth (address b.entry 504) 504,[]⟩]

end Quic.FrameAck.RISCV64
