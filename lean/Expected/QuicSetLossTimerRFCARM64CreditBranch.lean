import Expected.QuicSetLossTimerRFCARM64Carry
import Expected.QuicSetLossTimerAmplification

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64

def CreditBranchExpected : Prop :=
  ∀ rx tx : Word,
    let low := rx * 3
    let high := (((rx.zeroExtend 128) * 3) >>> 64).truncate 64
    let added := AddWithCarry64 tx 1200 false
    let neededHigh : Word := if added.2.c then 1 else 0
    let carry := (AddWithCarry64 low (~~~added.1) true).2.c
    ConditionHolds .CC (AddWithCarry64 high (~~~neededHigh) carry).2 =
      decide (3 * rx.toNat < tx.toNat + datagramSize)

end Quic.SetLossTimer.RFC9002.ARM64
