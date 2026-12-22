import Expected.QuicFrameAckRISCV64RowCheck

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def rowLocateLog (b : Buffers) : List Event :=
  [⟨address b.entry 378,fetchWidth (address b.entry 378) 378,[]⟩,
   ⟨address b.entry 382,fetchWidth (address b.entry 382) 382,[]⟩]

end Quic.FrameAck.RISCV64
