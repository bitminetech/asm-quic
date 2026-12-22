import Expected.QuicOnAckRISCV64VisitBound

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

open Quic.RISCV64.WordRAM

variable {α : Type}

abbrev SentLog (α : Type) := List (Observation (Sum SpaceLog (Sum RecordLog (Sum RecordGone.RISCV64.History α))))

end Quic.OnAck.RISCV64
