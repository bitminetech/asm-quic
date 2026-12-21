import Reference.QuicOnAckBatch

namespace Quic.OnAck

structure Receipt where
  number : Word
  time : Word
  info : Word
  deriving DecidableEq, Repr

namespace Receipt

def space (r : Receipt) := r.info &&& 3
def retained (r : Receipt) : Retained :=
  ⟨⟨r.space.toNat,r.number.toNat,r.time.toNat,r.info.getLsbD 2⟩,r.info.getLsbD 3⟩

def covered (r : Receipt) (space : Word) (rs : List Range) :=
  decide (r.space = space) && rs.any (·.contains r.number.toNat)

def fresh (r : Receipt) := r.info &&& 12 = 8
instance (r : Receipt) : Decidable r.fresh := inferInstanceAs (Decidable (r.info &&& 12 = 8))

def mark (r : Receipt) := {r with info := r.info ||| 4}

end Receipt

/-- Low bits carry any new acknowledgement, elicitation, largest send time,
and first peer validation, in that order. A time is read only after a match. -/
structure Evidence where
  flags : Word
  stamp : Option Word
  deriving DecidableEq, Repr

def Evidence.add (e : Evidence) (mask : Word) : Evidence := {e with flags := e.flags ||| mask}

def Evidence.remember (e : Evidence) (time : Word) : Evidence :=
  ⟨e.flags ||| 4,some time⟩

def Receipt.report (r : Receipt) (largest : Word) (e : Evidence) : Evidence :=
  if r.fresh then
    if r.number = largest then (e.add 1).remember r.time else e.add 1
  else e

def Receipt.apply (r : Receipt) (space largest : Word) (rs : List Range) (e : Evidence) :=
  if r.covered space rs then r.report largest e else e

def scanReceipts (space largest : Word) (rs : List Range) (rows : List Receipt) (e : Evidence) :=
  rows.foldl (fun s r => r.apply space largest rs s) e

end Quic.OnAck
