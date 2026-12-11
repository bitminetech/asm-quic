import Std

namespace Quic.Reference.CrxTouches

abbrev Word := BitVec 64

structure Interval where
  start : Word
  stop : Word

/-- Internal CRYPTO reassembly treats exact adjacency as a merge opportunity. -/
def touches (incoming : Interval) (received : List Interval) : Bool :=
  received.any fun r => r.start ≤ incoming.stop && incoming.start ≤ r.stop

def result (incoming : Interval) (received : List Interval) : Word :=
  if touches incoming received then 1 else 0

end Quic.Reference.CrxTouches
