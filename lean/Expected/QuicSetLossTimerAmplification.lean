import Reference.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002

/-- Compare the high halves first, then compare the low halves on a tie.
These are the two halves of the mathematical path-credit operands. -/
def amplificationWordComparison (received transmitted : Word) : Prop :=
  let divisor := 2 ^ 64
  let credit := 3 * received.toNat
  let needed := transmitted.toNat + datagramSize
  credit / divisor < needed / divisor ∨
    (credit / divisor = needed / divisor ∧ credit % divisor < needed % divisor)

def AmplificationComparison : Prop :=
  ∀ received transmitted : Word,
    amplificationWordComparison received transmitted ↔
      3 * received.toNat < transmitted.toNat + datagramSize

end Quic.SetLossTimer.RFC9002
