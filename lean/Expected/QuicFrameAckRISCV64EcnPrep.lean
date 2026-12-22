import Expected.QuicFrameAckRISCV64EcnTest

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def ecnPrepLog (b : Buffers) : List Event :=
  [⟨address b.entry 408,fetchWidth (address b.entry 408) 408,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 410,fetchWidth (address b.entry 410) 410,[]⟩,
   ⟨address b.entry 414,fetchWidth (address b.entry 414) 414,[]⟩,
   ⟨address b.entry 418,fetchWidth (address b.entry 418) 418,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 420,fetchWidth (address b.entry 420) 420,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 422,fetchWidth (address b.entry 422) 422,[]⟩,
   ⟨address b.entry 424,fetchWidth (address b.entry 424) 424,[]⟩]

end Quic.FrameAck.RISCV64
