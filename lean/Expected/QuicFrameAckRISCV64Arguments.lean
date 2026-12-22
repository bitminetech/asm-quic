import Expected.QuicFrameAckRISCV64Guards

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstArgumentsLog (b : Buffers) : List Event :=
  [⟨address b.entry 204,fetchWidth (address b.entry 204) 204,[]⟩,
   ⟨address b.entry 206,fetchWidth (address b.entry 206) 206,[]⟩,
   ⟨address b.entry 210,fetchWidth (address b.entry 210) 210,[]⟩]

def extraArgumentsLog (b : Buffers) : List Event :=
  [⟨address b.entry 316,fetchWidth (address b.entry 316) 316,[]⟩,
   ⟨address b.entry 318,fetchWidth (address b.entry 318) 318,[]⟩,
   ⟨address b.entry 322,fetchWidth (address b.entry 322) 322,[]⟩]

end Quic.FrameAck.RISCV64
