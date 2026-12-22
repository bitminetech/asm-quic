import Expected.QuicOnAckGrowthRound
import Expected.QuicOnAckRISCV64ThroughGrowth

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

open Quic.RISCV64.WordRAM
variable {α : Type}

def growthCharge {α : Type} (charge : α → Nat) :=
  detectCharge (Sum.elim (List.length (α := CCAcked.TraceEvent)) charge)

end Quic.OnAck.RISCV64
