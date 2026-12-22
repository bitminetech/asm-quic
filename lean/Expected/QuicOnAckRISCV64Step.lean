import Expected.QuicHeapAllocRISCV64
import Expected.QuicOnAckRISCV64Bytes
import Models.RISCV64Dispatch

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def HasWord (s : RAMMachine) (n : Nat) (v : Address) : Prop :=
  if n = 0 then v = 0 else s.regs.get? (xreg n) = some (word n v)

end Quic.OnAck.RISCV64
