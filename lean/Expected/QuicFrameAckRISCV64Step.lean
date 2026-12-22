import Expected.QuicFrameAckRISCV64Bytes
import Expected.QuicHeapAllocRISCV64
import Models.RISCV64Dispatch

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def address (base : Address) (off : Nat) : Address := base + BitVec.ofNat 64 off

end Quic.FrameAck.RISCV64
