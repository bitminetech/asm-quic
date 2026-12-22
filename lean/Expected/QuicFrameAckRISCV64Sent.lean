import Expected.QuicFrameAckRISCV64ThroughSpace

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def sentLog (k : SpaceID) (b : Buffers) : List Event :=
  [⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[(.read,cell .linuxRV b 184,8)]⟩,
   ⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[]⟩,
   ⟨address b.entry 108,fetchWidth (address b.entry 108) 108,[(.read,b.connection+k.offset+8,8)]⟩,
   ⟨address b.entry 112,fetchWidth (address b.entry 112) 112,[(.read,workAt b 64,8)]⟩,
   ⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[]⟩]

end Quic.FrameAck.RISCV64
