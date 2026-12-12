import Requirements.QuicStreamCredit

namespace Quic.StreamCredit

def ReferenceExpected : Prop :=
  ∀ w s, valid w s →
    let result := reference w s
    result.streamFinal = s.streamFinal ∧
    (streamOpen s → CreditContract w.stream maxStreamData s.stream result.stream) ∧
    (¬ streamOpen s → result.stream = s.stream) ∧
    CreditContract w.connection maxData s.connection result.connection

end Quic.StreamCredit
