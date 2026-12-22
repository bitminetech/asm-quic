import Expected.QuicFrameAckRISCV64FirstRead

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry 220,fetchWidth (address b.entry 220) 220,[(.read,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[(.read,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 224,fetchWidth (address b.entry 224) 224,[(.read,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 226,fetchWidth (address b.entry 226) 226,[]⟩,
   ⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[]⟩]

def extraAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry 332,fetchWidth (address b.entry 332) 332,[(.read,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[(.read,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 336,fetchWidth (address b.entry 336) 336,[]⟩,
   ⟨address b.entry 338,fetchWidth (address b.entry 338) 338,[]⟩]

end Quic.FrameAck.RISCV64
