import Expected.QuicFrameAckRISCV64ThroughLimit
import Expected.QuicFrameAckRows

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def seedLog (b : Buffers) : List Event :=
  [⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩,
   ⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[(.write,workAt b 128,8)]⟩,
   ⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[(.write,workAt b 136,8)]⟩,
   ⟨address b.entry 260,fetchWidth (address b.entry 260) 260,[]⟩]

end Quic.FrameAck.RISCV64
