import Expected.QuicFrameAckRISCV64ByteState

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 154,fetchWidth (address b.entry 154) 154,[]⟩,
   ⟨address b.entry 156,fetchWidth (address b.entry 156) 156,[]⟩,
   ⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[]⟩]

def extraGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[]⟩,
   ⟨address b.entry 268,fetchWidth (address b.entry 268) 268,[]⟩,
   ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩]

end Quic.FrameAck.RISCV64
