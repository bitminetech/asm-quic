import Expected.QuicFrameAckRISCV64Select

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def firstPrepareSaveLog (b : Buffers) : List Event :=
  [⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[(.write,cell .linuxRV b 144,8)]⟩]

def firstPrepareTailLog (b : Buffers) : List Event :=
  [⟨address b.entry 176,fetchWidth (address b.entry 176) 176,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[]⟩,
   ⟨address b.entry 180,fetchWidth (address b.entry 180) 180,[]⟩]

def firstPrepareLog (b : Buffers) (wire : Wire) :=
  firstPrepareSaveLog b ++ (firstSelectLog b wire ++ firstPrepareTailLog b)

def extraPrepareSaveLog (b : Buffers) : List Event :=
  [⟨address b.entry 274,fetchWidth (address b.entry 274) 274,[(.write,cell .linuxRV b 160,8)]⟩]

def extraPrepareTailLog (b : Buffers) : List Event :=
  [⟨address b.entry 288,fetchWidth (address b.entry 288) 288,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[]⟩,
   ⟨address b.entry 292,fetchWidth (address b.entry 292) 292,[]⟩]

def extraPrepareLog (b : Buffers) (wire : Wire) :=
  extraPrepareSaveLog b ++ (extraSelectLog b wire ++ extraPrepareTailLog b)

end Quic.FrameAck.RISCV64
