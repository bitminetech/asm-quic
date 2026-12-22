import Expected.QuicFrameAckRISCV64Publish

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

open Quic.HeapFree.Registered (Event)
def truncLog (b : Buffers) : List Event :=
  [⟨address b.entry 490,fetchWidth (address b.entry 490) 490,[]⟩,⟨address b.entry 492,fetchWidth (address b.entry 492) 492,[]⟩]

end Quic.FrameAck.RISCV64
