import Expected.QuicFrameAckRISCV64RowLocate

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def rowStoreLog (b : Buffers) (i : Nat) : List Event :=
  [⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[(.write,workAt b (rowOffset i),8)]⟩,
   ⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[(.write,workAt b (rowOffset i+8),8)]⟩]

end Quic.FrameAck.RISCV64
