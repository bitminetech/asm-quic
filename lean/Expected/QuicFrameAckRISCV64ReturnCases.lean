import Expected.QuicFrameAckRISCV64Position

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def successLog (b : Buffers) : List Event :=
  [⟨address b.entry 472,fetchWidth (address b.entry 472) 472,[]⟩,
   ⟨address b.entry 474,fetchWidth (address b.entry 474) 474,[]⟩]

def malformedLog (b : Buffers) : List Event :=
  [⟨address b.entry 476,fetchWidth (address b.entry 476) 476,[]⟩,
   ⟨address b.entry 478,fetchWidth (address b.entry 478) 478,[]⟩]

def violationLog (b : Buffers) : List Event :=
  [⟨address b.entry 480,fetchWidth (address b.entry 480) 480,[]⟩]

end Quic.FrameAck.RISCV64
