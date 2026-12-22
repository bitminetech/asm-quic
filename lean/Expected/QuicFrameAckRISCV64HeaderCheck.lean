import Expected.QuicFrameAckRISCV64ThroughHeader

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def headerCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨address b.entry 80,fetchWidth (address b.entry 80) 80,[]⟩]

end Quic.FrameAck.RISCV64
