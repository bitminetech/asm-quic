import Expected.QuicDropSpaceRecordsContract
import Expected.QuicHistoryReserveBaseline
import Expected.QuicOnAckCost
import Expected.QuicOnAckGoneKey
import Expected.QuicOnAckX86ABI
import Expected.QuicOnAckX86GoneEnv
import Expected.QuicOnAckX86Invoke
import Expected.QuicOnAckX86RecordCall
import Expected.QuicOnAckX86SpaceCall
import Expected.QuicRecordGoneX86
import Models.QuicCrxTouchesX86_64
import X86.Theorems

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {count i : Nat}

def sentCharge {α : Type} (charge : α → Nat) :=
  spaceCharge (recordCharge (Sum.elim RecordGone.X86_64.History.count charge))

end Quic.OnAck.X86_64
