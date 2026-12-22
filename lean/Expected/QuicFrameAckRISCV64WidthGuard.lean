import Expected.QuicFrameAckRISCV64GapGuard

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def widthGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 358,fetchWidth (address b.entry 358) 358,[]⟩,
   ⟨address b.entry 362,fetchWidth (address b.entry 362) 362,[]⟩]

end Quic.FrameAck.RISCV64
