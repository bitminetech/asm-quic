import Expected.QuicCloseTimerRISCV64
import Expected.QuicDropSpaceRecordsContract
import Expected.QuicHistoryReserveBaseline
import Expected.QuicOnAckCost
import Expected.QuicOnAckGoneKey
import Expected.QuicOnAckRISCV64ABI
import Expected.QuicOnAckRISCV64GoneEnv
import Expected.QuicOnAckRISCV64Invoke
import Expected.QuicOnAckRISCV64RecordCall
import Expected.QuicOnAckRISCV64SpaceCall
import Expected.QuicRecordGoneRISCV64

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

open Quic.RISCV64.WordRAM

variable {count i : Nat}

def sentCharge {α : Type} (charge : α → Nat) :=
  spaceCharge (recordCharge (Sum.elim RecordGone.RISCV64.History.count charge))

end Quic.OnAck.RISCV64
