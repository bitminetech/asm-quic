import Reference.QuicConnClose
import Requirements.QuicPTOPeriodUncapped

namespace Quic.ConnClose

open Quic.PTOPeriodUncapped (countOffset smoothOffset varianceOffset delayOffset)

def stateOffset : Word := 8
def flagsOffset : Word := 72
def errorOffset : Word := 80
def reasonOffset : Word := 88

/-- Little-endian words backed by the architecture's memory. Unlisted connection
bytes remain unchanged. The caller's temporary frame is modeled separately. -/
def connectionWrites (conn : Word) (transition : Option Transition) : List (Word × Word) :=
  match transition with
  | none => []
  | some update =>
    [(conn + errorOffset, update.error)] ++
    (update.reason.toList.map fun reason => (conn + reasonOffset, reason)) ++
    [(conn + stateOffset, update.state), (conn + flagsOffset, update.flags),
     (conn + countOffset, update.timers.count), (conn + 0x920, update.timers.closeAt),
     (conn + 0x900, update.timers.lossAt), (conn + 0x928, update.timers.pingAt)]

def outcome (readWord : Word → Word) (conn now error reason : Word) : Word × List (Word × Word) :=
  let (status, transition) :=
    reference (readWord (conn + stateOffset)) (readWord (conn + flagsOffset))
      (readWord (conn + reasonOffset)) (readWord error) (readWord reason) (readWord now) (readWord (conn + smoothOffset))
      (readWord (conn + varianceOffset)) (readWord (conn + delayOffset))
  (status, connectionWrites conn transition)

end Quic.ConnClose
