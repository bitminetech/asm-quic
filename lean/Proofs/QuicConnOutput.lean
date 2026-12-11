import Expected.QuicConnOutput

namespace Quic.ConnOutput

theorem last_credit : LastCreditExpected := by
  intro c bytes server validated admitted length exhausted
  simp [Credit.blocked, server, validated] at admitted
  constructor
  · simpa [Credit.blocked, Credit.charge, server, validated] using exhausted
  · omega

theorem credit_word_comparison : CreditWordComparisonExpected := by
  intro rx tx
  dsimp only
  unfold maxDatagram
  omega

theorem ordinary_credit : OrdinaryCreditExpected := by
  intro window flight
  omega

theorem empty_observation : EmptyObservationExpected := by
  intro prior c o
  simp [nextUnderused, Opportunity.ordinary, and_assoc]

theorem successful_fill : SuccessfulFillExpected := by
  intro prior c o inFlight
  by_cases admitted : o.inFlight + maxDatagram ≤ o.window <;>
    by_cases fill : o.window ≤ inFlight <;>
    simp [nextUnderused, Opportunity.ordinary, admitted, fill]

#print axioms last_credit
#print axioms credit_word_comparison
#print axioms ordinary_credit
#print axioms empty_observation
#print axioms successful_fill

end Quic.ConnOutput
