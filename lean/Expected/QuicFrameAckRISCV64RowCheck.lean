import Expected.QuicFrameAckRISCV64WidthGuard

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def rowCheckLog (b : Buffers) : List Event :=
  [⟨address b.entry 366,fetchWidth (address b.entry 366) 366,[]⟩,
   ⟨address b.entry 370,fetchWidth (address b.entry 370) 370,[]⟩,
   ⟨address b.entry 374,fetchWidth (address b.entry 374) 374,[]⟩]

end Quic.FrameAck.RISCV64
