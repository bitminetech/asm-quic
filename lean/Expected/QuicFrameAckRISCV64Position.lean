import Expected.QuicFrameAckRISCV64Truncated
import Expected.QuicFrameAckSpaceLink

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def positionLog (b : Buffers) : List Event :=
  [⟨address b.entry 482,fetchWidth (address b.entry 482) 482,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 484,fetchWidth (address b.entry 484) 484,[]⟩,
   ⟨address b.entry 488,fetchWidth (address b.entry 488) 488,[]⟩]

end Quic.FrameAck.RISCV64
