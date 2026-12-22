import Expected.QuicActionARM64
import Expected.QuicDerSigGetARM64Baseline
import Expected.QuicDropSpaceRecordsContract
import Expected.QuicHistoryReserveBaseline
import Expected.QuicOnAckARM64ABI
import Expected.QuicOnAckARM64GoneEnv
import Expected.QuicOnAckARM64Invoke
import Expected.QuicOnAckARM64RecordCall
import Expected.QuicOnAckARM64SpaceCall
import Expected.QuicOnAckCost
import Expected.QuicOnAckGoneKey
import Expected.QuicRecordGoneARM64
import Requirements.QuicRd8ARM64

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Arm64
variable {count i : Nat}

def sentCharge {α : Type} (charge : α → Nat) :=
  spaceCharge (recordCharge (Sum.elim RecordGone.ARM64.History.count charge))

end Quic.OnAck.ARM64
