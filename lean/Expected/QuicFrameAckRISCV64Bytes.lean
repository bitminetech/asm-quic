import Expected.QuicFrameAckRISCV64Frame
import Expected.QuicStreamFreeView

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedBytesView)
open Quic.FrameAck.Registered
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def bytes (a : Invocation) := mappedBytesView a.physical

variable {a : Invocation}

end Quic.FrameAck.RISCV64
