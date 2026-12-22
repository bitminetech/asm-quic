import Expected.QuicFrameAckRISCV64SpaceRun

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def beforeSpaceLog (b : Buffers) : List Event :=
  [⟨address b.entry 84,fetchWidth (address b.entry 84) 84,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[(.read,workAt b 88,8)]⟩,
   ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[]⟩,
   ⟨address b.entry 92,fetchWidth (address b.entry 92) 92,[]⟩,
   ⟨address b.entry 94,fetchWidth (address b.entry 94) 94,[(.write,cell .linuxRV b 176,8)]⟩,
   ⟨address b.entry 96,fetchWidth (address b.entry 96) 96,[]⟩,
   ⟨address b.entry 98,fetchWidth (address b.entry 98) 98,[]⟩]

end Quic.FrameAck.RISCV64
