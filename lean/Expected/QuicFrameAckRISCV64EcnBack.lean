import Expected.QuicFrameAckRISCV64EcnCheck

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def ecnBackLog (b : Buffers) : List Event :=
  [⟨address b.entry 432,fetchWidth (address b.entry 432) 432,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 434,fetchWidth (address b.entry 434) 434,[(.read,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry 436,fetchWidth (address b.entry 436) 436,[]⟩]

end Quic.FrameAck.RISCV64
