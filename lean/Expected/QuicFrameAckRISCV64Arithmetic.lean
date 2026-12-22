import Expected.QuicFrameAckRISCV64Truncated
import Expected.QuicFrameAckSpaceChoice

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def arithmeticLog (b : Buffers) (raw ex : Address) : List Event :=
  [⟨address b.entry 136,fetchWidth (address b.entry 136) 136,[]⟩,
   ⟨address b.entry 140,fetchWidth (address b.entry 140) 140,[]⟩,
   ⟨address b.entry 144,fetchWidth (address b.entry 144) 144,[]⟩] ++
    if raw <<< ex.toNat >>> ex.toNat = raw then [] else
      [⟨address b.entry 148,fetchWidth (address b.entry 148) 148,[]⟩]

end Quic.FrameAck.RISCV64
