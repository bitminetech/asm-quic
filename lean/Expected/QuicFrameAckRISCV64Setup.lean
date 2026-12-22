import Expected.QuicFrameAckRISCV64Prologue
import Expected.QuicFrameAckWork

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def setupLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[(.read,b.request,8)]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[]⟩,
   ⟨address b.entry 36,fetchWidth (address b.entry 36) 36,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 40,fetchWidth (address b.entry 40) 40,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 44,fetchWidth (address b.entry 44) 44,[(.write,workAt b 96,8)]⟩,
   ⟨address b.entry 48,fetchWidth (address b.entry 48) 48,[(.write,workAt b 104,8)]⟩,
   ⟨address b.entry 52,fetchWidth (address b.entry 52) 52,[(.read,b.request+32,8)]⟩,
   ⟨address b.entry 56,fetchWidth (address b.entry 56) 56,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[(.write,cell .linuxRV b 224,8)]⟩,
   ⟨address b.entry 60,fetchWidth (address b.entry 60) 60,[(.write,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[]⟩,
   ⟨address b.entry 70,fetchWidth (address b.entry 70) 70,[]⟩,
   ⟨address b.entry 72,fetchWidth (address b.entry 72) 72,[]⟩]

end Quic.FrameAck.RISCV64
