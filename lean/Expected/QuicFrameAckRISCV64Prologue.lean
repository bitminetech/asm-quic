import Expected.QuicFrameAckRISCV64Step
import Expected.QuicFrameAckShared
import Expected.QuicTPWriteRISCV64Platform

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

def initLog (b : Buffers) : List Event :=
  [⟨address b.entry 2,fetchWidth (address b.entry 2) 2,[(.write,cell .linuxRV b 0,8)]⟩,
   ⟨address b.entry 4,fetchWidth (address b.entry 4) 4,[(.write,cell .linuxRV b 8,8)]⟩,
   ⟨address b.entry 6,fetchWidth (address b.entry 6) 6,[(.write,cell .linuxRV b 16,8)]⟩,
   ⟨address b.entry 8,fetchWidth (address b.entry 8) 8,[(.write,cell .linuxRV b 24,8)]⟩,
   ⟨address b.entry 10,fetchWidth (address b.entry 10) 10,[(.write,cell .linuxRV b 32,8)]⟩,
   ⟨address b.entry 12,fetchWidth (address b.entry 12) 12,[(.write,cell .linuxRV b 40,8)]⟩,
   ⟨address b.entry 14,fetchWidth (address b.entry 14) 14,[(.write,cell .linuxRV b 48,8)]⟩,
   ⟨address b.entry 16,fetchWidth (address b.entry 16) 16,[(.write,cell .linuxRV b 56,8)]⟩,
   ⟨address b.entry 18,fetchWidth (address b.entry 18) 18,[(.write,cell .linuxRV b 64,8)]⟩,
   ⟨address b.entry 20,fetchWidth (address b.entry 20) 20,[(.write,cell .linuxRV b 72,8)]⟩,
   ⟨address b.entry 22,fetchWidth (address b.entry 22) 22,[(.write,cell .linuxRV b 80,8)]⟩,
   ⟨address b.entry 24,fetchWidth (address b.entry 24) 24,[(.write,cell .linuxRV b 88,8)]⟩,
   ⟨address b.entry 26,fetchWidth (address b.entry 26) 26,[(.write,cell .linuxRV b 96,8)]⟩]

end Quic.FrameAck.RISCV64
