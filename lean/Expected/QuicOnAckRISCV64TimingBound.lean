import Expected.QuicOnAckRISCV64ThroughSample
import Expected.QuicOnAckTiming

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

open Quic.RISCV64.WordRAM
def sampleCharge {α : Type} (charge : α → Nat) :=
  sentCharge (Sum.elim (List.length (α := RTTSample.TraceEvent)) charge)

end Quic.OnAck.RISCV64
