import Expected.QuicFrameAckRISCV64Tests

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstEmptyLog (b : Buffers) : List Event :=
  [⟨address b.entry 230,fetchWidth (address b.entry 230) 230,[]⟩,
   ⟨address b.entry 232,fetchWidth (address b.entry 232) 232,[]⟩]

def extraEmptyLog (b : Buffers) : List Event :=
  [⟨address b.entry 340,fetchWidth (address b.entry 340) 340,[]⟩]

end Quic.FrameAck.RISCV64
