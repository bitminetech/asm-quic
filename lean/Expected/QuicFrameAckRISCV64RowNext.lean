import Expected.QuicFrameAckRISCV64RowStore

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def rowNextLog (b : Buffers) : List Event :=
  [⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[]⟩,
   ⟨address b.entry 394,fetchWidth (address b.entry 394) 394,[]⟩,
   ⟨address b.entry 396,fetchWidth (address b.entry 396) 396,[]⟩]

end Quic.FrameAck.RISCV64
