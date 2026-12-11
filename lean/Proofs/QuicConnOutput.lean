import Models.QuicConnOutput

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

theorem empty_observation : EmptyObservationExpected emptyUnderused := by
  intro prior c o e
  by_cases blocked : c.blocked = true <;> cases room : o.actionRoom <;>
    cases active : o.keysAndActive <;> cases ring : o.ringRoom <;>
    simp [emptyUnderused, expectedEmptyUnderused, blocked, room, active, ring]
  by_cases full : o.window ≤ o.inFlight
  · have residual : ¬ o.inFlight < o.window := by omega
    simp [full, residual]
  · have residual : o.inFlight < o.window := by omega
    by_cases admitted : o.inFlight + maxDatagram ≤ o.window <;>
      have within : (o.window < o.inFlight + maxDatagram) ↔
          ¬ (o.inFlight + maxDatagram ≤ o.window) := by omega
    all_goals
      cases app : e.app <;> cases crypto : e.crypto <;> cases probe : e.probe <;>
        simp [EmptyBuild.ready, Opportunity.ordinary, full, residual, admitted, within,
          app, crypto, probe]

theorem successful_fill : SuccessfulFillExpected := by
  intro prior o inFlight
  by_cases admitted : o.inFlight + maxDatagram ≤ o.window <;>
    by_cases fill : o.window ≤ inFlight <;>
    simp [expectedCommittedUnderused, Opportunity.ordinary, admitted, fill]

#print axioms last_credit
#print axioms credit_word_comparison
#print axioms ordinary_credit
#print axioms empty_observation
#print axioms successful_fill

end Quic.ConnOutput
