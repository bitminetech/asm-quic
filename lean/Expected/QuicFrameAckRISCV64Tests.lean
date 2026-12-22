import Expected.QuicFrameAckRISCV64Stage

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstStatusLog (b : Buffers) : List Event :=
  [⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[]⟩]

def firstPointerLog (b : Buffers) : List Event :=
  [⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩]

def extraStatusLog (b : Buffers) : List Event :=
  [⟨address b.entry 330,fetchWidth (address b.entry 330) 330,[]⟩]

def extraPointerLog (b : Buffers) : List Event :=
  [⟨address b.entry 342,fetchWidth (address b.entry 342) 342,[]⟩]

end Quic.FrameAck.RISCV64
