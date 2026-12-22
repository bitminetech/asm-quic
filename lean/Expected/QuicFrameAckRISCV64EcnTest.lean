import Expected.QuicFrameAckRISCV64Reject

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def ecnTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 398,fetchWidth (address b.entry 398) 398,[(.read,workAt b 96,8)]⟩,
   ⟨address b.entry 402,fetchWidth (address b.entry 402) 402,[]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[]⟩]

end Quic.FrameAck.RISCV64
