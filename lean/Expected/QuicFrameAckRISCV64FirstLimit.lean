import Expected.QuicFrameAckRISCV64ThroughFirst

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstLimitLog (b : Buffers) : List Event :=
  [⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[(.read,workAt b 64,8)]⟩,
   ⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩]

end Quic.FrameAck.RISCV64
