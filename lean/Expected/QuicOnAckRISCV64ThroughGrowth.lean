import Expected.QuicOnAckGrowthEffect
import Expected.QuicOnAckRISCV64DetectionPath
import Expected.QuicOnAckRISCV64GrowthExecute

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

open Quic.RISCV64.WordRAM
abbrev GrowthTrace (α : Type) := DetectTrace (Sum GrowthLog α)

end Quic.OnAck.RISCV64
