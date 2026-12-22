import Expected.QuicFrameAckDelivery
import Expected.QuicFrameAckRISCV64ThroughEcn

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Quic.RISCV64.WordRAM

def issueLog (b : Buffers) : List Event :=
  [⟨address b.entry 438,fetchWidth (address b.entry 438) 438,[]⟩,
   ⟨address b.entry 440,fetchWidth (address b.entry 440) 440,[]⟩,
   ⟨address b.entry 444,fetchWidth (address b.entry 444) 444,[(.write,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[(.write,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 452,fetchWidth (address b.entry 452) 452,[(.write,cell .linuxRV b 208,8)]⟩,
   ⟨address b.entry 456,fetchWidth (address b.entry 456) 456,[(.read,workAt b 88,8)]⟩,
   ⟨address b.entry 460,fetchWidth (address b.entry 460) 460,[(.write,cell .linuxRV b 216,8)]⟩,
   ⟨address b.entry 464,fetchWidth (address b.entry 464) 464,[]⟩,
   ⟨address b.entry 466,fetchWidth (address b.entry 466) 466,[]⟩]

end Quic.FrameAck.RISCV64
