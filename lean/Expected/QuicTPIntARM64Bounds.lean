import Expected.QuicTPIntARM64Trace

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def StageObservation.count (o : StageObservation) : Nat :=
  o.setup.length + o.writer.length + o.copy.length

/-- Counts architectural observations. Each modeled instruction contributes at
    least one observation, so this also bounds modeled retired instructions. -/
def CallObservation.count (o : CallObservation) : Nat :=
  o.prologue.length + o.width.length + o.bridgeZero.length + o.id.count +
    o.bridgeOne.length + o.length.count + o.bridgeTwo.length + o.value.count +
    o.bridgeThree.length + o.finish.length

def ObservationBoundExpected : Prop :=
  ∀ base s (e : CallEntry base s) o, CallObserved base s e o →
    o.count ≤ 768

end Quic.TPInt.ARM64
