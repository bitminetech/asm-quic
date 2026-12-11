import Reference.QuicCloseTimer

namespace Quic.ConnDrain

abbrev Word := BitVec 64

structure Transition where
  state : Word
  flags : Word
  peerError : Option Word
  timers : CloseTimer.Update

/-- Receive a close or a stateless reset (RFC 9000 §10.2.2).
A connection already draining or beyond receives no update. A locally
closing connection keeps its previously recorded error. -/
def reference (state flags peerError now smooth variance maxDelay : Word) :
    Word × Option Transition :=
  if 4 ≤ state.toNat then (0, none)
  else
    let error := if state = 3 then none else some peerError
    let (_, timers) := CloseTimer.reference now smooth variance maxDelay
    (0, some ⟨4, (flags ||| 4) &&& ~~~512, error, timers⟩)

end Quic.ConnDrain
