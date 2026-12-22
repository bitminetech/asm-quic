import Expected.QuicOnAckDetectorAgrees
import Expected.QuicOnAckRISCV64DetectEnv
import Expected.QuicOnAckRISCV64ThroughSample
import Expected.QuicOnAckTiming

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

open Quic.RISCV64.WordRAM

abbrev DetectTrace (α : Type) := SampleTrace (Sum DetectLog α)

end Quic.OnAck.RISCV64
