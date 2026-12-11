import Reference.QuicPersistentCongestion

namespace Quic.PersistentCongestion

/-- The summary fits the ABI word and captures exactly the existential RFC test.
The producer proves summary equality separately for its complete batch. -/
def ReferenceExpected : Prop :=
  ∀ state : RecoveryState, ∀ history : List Packet,
    maximumSpan state.firstRTT history < 2^64 ∧
    (state.duration < maximumSpan state.firstRTT history ↔ state.establishes history) ∧
    (state.firstRTT = noSample → maximumSpan state.firstRTT history = 0)

/-- The production comparison may return false when an intermediate exceeds a
machine word. The test is against the full natural-number duration. -/
def ArithmeticExpected (exceeds : Word → Word → Word → Word → Bool) : Prop :=
  ∀ (span : Word) (state : RecoveryState), exceeds span state.smoothedRTT state.variance state.maxAckDelay =
    decide (state.duration < span.toNat)

end Quic.PersistentCongestion
