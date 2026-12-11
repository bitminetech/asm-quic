import Reference.QuicPhaseStart
import Expected.QuicCloseTimerArithmetic
import Requirements.QuicPTOPeriodUncapped

namespace Quic.PhaseStart

open Quic.PTOPeriodUncapped (smoothOffset varianceOffset delayOffset countOffset)

def nextOffset : Word := 0x540
def phaseFirstOffset : Word := 0x7e8
def previousUntilOffset : Word := 0x7d8

def outcome (readWord : Word → Word) (conn now : Word) : Word × List (Word × Word) :=
  let (status, update) := reference
    (readWord (conn + nextOffset)) (readWord now)
    (readWord (conn + smoothOffset)) (readWord (conn + varianceOffset))
    (readWord (conn + delayOffset)) (readWord (conn + countOffset))
  (status, [(conn + phaseFirstOffset, update.phaseFirst), (conn + previousUntilOffset, update.previousUntil)])

def ArithmeticExpected : Prop :=
  ∀ now smooth variance maxDelay count : Word,
    CloseTimer.checkedDeadline now (PTOPeriodUncapped.period 2 smooth variance maxDelay count).2 =
      deadline now smooth variance maxDelay count

end Quic.PhaseStart
