import Arm64.Trusted.ISA.Semantics
import Reference.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64

def CarryChainExpected : Prop :=
  ∀ leftHigh leftLow rightHigh rightLow : Word,
    let carry := (AddWithCarry64 leftLow (~~~rightLow) true).2.c
    let high := (AddWithCarry64 leftHigh (~~~rightHigh) carry).2
    ConditionHolds .CC high =
      decide (leftHigh < rightHigh ∨ (leftHigh = rightHigh ∧ leftLow < rightLow))

def CreditWordsExpected : Prop :=
  ∀ rx tx : Word,
    let low := rx * 3
    let high := (((rx.zeroExtend 128) * 3) >>> 64).truncate 64
    let added := AddWithCarry64 tx 1200 false
    let neededHigh : Word := if added.2.c then 1 else 0
    low.toNat = (3 * rx.toNat) % (2 ^ 64) ∧
    high.toNat = (3 * rx.toNat) / (2 ^ 64) ∧
    added.1.toNat = (tx.toNat + datagramSize) % (2 ^ 64) ∧
    neededHigh.toNat = (tx.toNat + datagramSize) / (2 ^ 64)

end Quic.SetLossTimer.RFC9002.ARM64
