import Expected.QuicFrameAckRISCV64LoopGate

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def gapGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 344,fetchWidth (address b.entry 344) 344,[]⟩,
   ⟨address b.entry 346,fetchWidth (address b.entry 346) 346,[(.read,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[(.read,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[]⟩,
   ⟨address b.entry 354,fetchWidth (address b.entry 354) 354,[]⟩]

end Quic.FrameAck.RISCV64
