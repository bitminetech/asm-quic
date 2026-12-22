import Expected.QuicFrameAckRISCV64Sent
import Expected.QuicFrameAckRounds

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.WordRAM

def byteOffset : ReadKind → Nat
  | .first => 182
  | .extra => 294

end Quic.FrameAck.RISCV64
