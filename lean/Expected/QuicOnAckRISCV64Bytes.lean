import Expected.QuicOnAckRISCV64Frame
import Expected.QuicOnAckRISCV64Registers
import Expected.QuicOnAckStack
import Expected.QuicStreamFreeView

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedBytesView)
open Quic.OnAck.Registered
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def bytes (a : Invocation) := mappedBytesView a.physical

variable {a : Invocation}

end Quic.OnAck.RISCV64
