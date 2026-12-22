import Expected.QuicOnAckRISCV64ThroughDetect
import Expected.QuicOnAckRISCV64TimingBound

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

open Quic.RISCV64.WordRAM

def detectCharge {α : Type} (charge : α → Nat) :=
  sampleCharge (Sum.elim DetectLoss.Machine.RISCV64.count charge)

end Quic.OnAck.RISCV64
