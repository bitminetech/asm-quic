import Expected.QuicFrameAckClip
import Expected.QuicFrameAckRISCV64Arguments
import Expected.QuicFrameAckRISCV64Position

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstSelectFullLog (b : Buffers) : List Event :=
  [⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩,
   ⟨address b.entry 168,fetchWidth (address b.entry 168) 168,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩,
   ⟨address b.entry 174,fetchWidth (address b.entry 174) 174,[]⟩]

def firstSelectShortLog (b : Buffers) : List Event :=
  [⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩,
   ⟨address b.entry 168,fetchWidth (address b.entry 168) 168,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩]

def firstSelectLog (b : Buffers) (wire : Wire) :=
  if wire.length ≤ 8 then firstSelectShortLog b else firstSelectFullLog b

def extraSelectFullLog (b : Buffers) : List Event :=
  [⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[]⟩,
   ⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩,
   ⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[]⟩,
   ⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[]⟩]

def extraSelectShortLog (b : Buffers) : List Event :=
  [⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[]⟩,
   ⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩,
   ⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[]⟩]

def extraSelectLog (b : Buffers) (wire : Wire) :=
  if wire.length ≤ 16 then extraSelectShortLog b else extraSelectFullLog b

end Quic.FrameAck.RISCV64
