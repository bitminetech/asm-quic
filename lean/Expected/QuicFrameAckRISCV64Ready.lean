import Expected.QuicFrameAckRISCV64ABI
import Expected.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+506,fetchWidth (address b.entry 506) 506,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+508,fetchWidth (address b.entry 508) 508,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+510,fetchWidth (address b.entry 510) 510,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+512,fetchWidth (address b.entry 512) 512,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+514,fetchWidth (address b.entry 514) 514,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+516,fetchWidth (address b.entry 516) 516,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+518,fetchWidth (address b.entry 518) 518,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+520,fetchWidth (address b.entry 520) 520,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+522,fetchWidth (address b.entry 522) 522,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+524,fetchWidth (address b.entry 524) 524,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+526,fetchWidth (address b.entry 526) 526,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+528,fetchWidth (address b.entry 528) 528,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+530,fetchWidth (address b.entry 530) 530,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+532,fetchWidth (address b.entry 532) 532,[]⟩,
   ⟨b.entry+534,fetchWidth (address b.entry 534) 534,[]⟩]

end Quic.FrameAck.RISCV64
