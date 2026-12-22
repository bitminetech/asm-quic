import Expected.QuicFrameAckRISCV64ThroughGap

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

open Quic.RISCV64.WordRAM

def widthLog (b : Buffers) (i prior gap len : Nat) : List Event :=
  if prior < gap+2 then [] else widthGuardLog b ++
    if gap+2+len ≤ prior then rowBackLog b i else []

end Quic.FrameAck.RISCV64
