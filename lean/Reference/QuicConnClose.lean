import Reference.QuicCloseTimer

namespace Quic.ConnClose

abbrev Word := BitVec 64

structure Transition where
  state : Word
  flags : Word
  error : Word
  reason : Option Word
  timers : CloseTimer.Update

/-- A local close queues CONNECTION_CLOSE and enters the closing period
(RFC 9000 §10.2.1). A close in any state at or beyond closing is
idempotent. A previously recorded application reason takes precedence. -/
def reference (state flags priorReason error reason now smooth variance maxDelay : Word) :
    Word × Option Transition :=
  if 3 ≤ state.toNat then (0, none)
  else
    let newReason := if priorReason = 0 then some reason else none
    let (_, timers) := CloseTimer.reference now smooth variance maxDelay
    (0, some ⟨3, flags ||| 516, error, newReason, timers⟩)

end Quic.ConnClose
