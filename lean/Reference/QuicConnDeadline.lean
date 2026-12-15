import Reference.QuicWakeAt

namespace Quic.ConnDeadline

abbrev Word := BitVec 64

/-- Public timer values in the order in which the scheduler considers them.
    The internal node schedule is outside ETHLIB's wire-format specification. -/
structure Timers where
  state : Word
  flags : Word
  loss : Word
  idle : Word
  close : Word
  ping : Word
  previous : Word
  ack : Word
  start : Word
  handshakeMs : Word
  now : Word

def Timers.handshake (t : Timers) : Word := t.start + t.handshakeMs * 1000

def Timers.eligible (t : Timers) : List Word :=
  if t.state = 5 then [t.now]
  else [t.loss,t.idle,t.close,t.ping,t.previous,t.ack] ++
    if t.flags &&& 16 = 0 then [t.handshake] else []

def reference (t : Timers) (wake : Word) : Word × Word :=
  (0, t.eligible.foldl (fun prior candidate => WakeAt.deadline candidate prior) wake)

end Quic.ConnDeadline
